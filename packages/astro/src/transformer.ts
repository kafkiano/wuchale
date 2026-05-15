import { parse } from '@astrojs/compiler'
import type {
    AttributeNode,
    CommentNode,
    ComponentNode,
    CustomElementNode,
    ElementNode,
    ExpressionNode,
    FragmentNode,
    FrontmatterNode,
    Node,
    RootNode,
    TextNode,
} from '@astrojs/compiler/types'
import { tsPlugin } from '@sveltejs/acorn-typescript'
import type * as Estree from 'acorn'
import { Parser } from 'acorn'
import type {
    CatalogExpr,
    CodePattern,
    HeuristicDetailsBase,
    HeuristicFunc,
    IndexTracker,
    Message,
    RuntimeConf,
    TransformOutput,
    UrlMatcher,
} from 'wuchale'
import { getKey } from 'wuchale'
import { MixedVisitor, nonWhitespaceText } from 'wuchale/adapter-utils'
import { parseScript, scriptParseOptionsWithComments, Transformer } from 'wuchale/adapter-vanilla'

const ExprParser = Parser.extend(tsPlugin())

export function parseExpr(content: string): [Estree.Expression, Estree.Comment[][]] {
    const [opts, comments] = scriptParseOptionsWithComments()
    return [ExprParser.parseExpressionAt(content, 0, opts), comments]
}

const tagNodes = ['element', 'component', 'custom-element']
const nodesWithChildren = [...tagNodes, 'fragment']

const rtRenderFunc = '_w_Tx_'

const u8decoder = new TextDecoder()

type MixedVisitorAstro = MixedVisitor<Node, TextNode, CommentNode, ExpressionNode>

export class AstroTransformer extends Transformer {
    byteArray: Uint8Array
    // state
    currentElement?: string | undefined
    inCompoundText: boolean = false
    frontMatterStart?: number

    // export reference resolution: exportPath → catalogIndex
    exportRefs: Map<string, number> = new Map()
    private _exportBaseName: string | null = null
    private _exportPropStack: string[] = []
    private _inExportDecl: boolean = false

    mixedVisitor: MixedVisitorAstro

    // astro's compiler gives wrong offsets for expressions
    correctedExprRanges: WeakMap<Node | AttributeNode, { start: number; end: number }> = new WeakMap()

    constructor(
        content: string,
        filename: string,
        index: IndexTracker,
        heuristic: HeuristicFunc,
        patterns: CodePattern[],
        catalogExpr: CatalogExpr,
        rtConf: RuntimeConf,
        matchUrl: UrlMatcher,
    ) {
        // trim() is VERY important, without it offset positions become wrong due to astro's parser
        super(content.trim(), filename, index, heuristic, patterns, catalogExpr, rtConf, matchUrl)
        this.byteArray = new Uint8Array(Buffer.from(this.content))
        this.heuristciDetails.insideProgram = false
        this.mixedVisitor = this.initMixedVisitor()
    }

    _byteOffsetToIndex = (offset?: number) => {
        // this is necessary because offsets come from astro's go parser, which works with bytes
        // and that can cause misalignments when there are unicode characters
        if (offset === undefined) {
            return -1
        }
        return u8decoder.decode(this.byteArray.slice(0, offset)).length
    }

    _saveCorrectedRanges = (nodes: Node[], containerEnd: number) => {
        for (const [i, child] of nodes.entries()) {
            const isExpr = child.type === 'expression'
            const isTag = tagNodes.includes(child.type)
            if (!(isExpr || isTag)) {
                continue
            }
            let start = this._byteOffsetToIndex(child.position?.start?.offset)
            if (isExpr) {
                start = this.content.indexOf('{', start)
            }
            const nextChild = nodes[i + 1]
            let end: number = this._byteOffsetToIndex(child.position?.end?.offset)
            if (nextChild != null) {
                end = this._byteOffsetToIndex(nextChild.position?.start?.offset)
                if (nextChild.type === 'expression') {
                    end = this.content.indexOf('{', end)
                }
            } else {
                const lookFor = isExpr ? '}' : '>'
                end = this.content.lastIndexOf(lookFor, containerEnd) + lookFor.length
            }
            this.correctedExprRanges.set(child, { start, end })
        }
    }

    getRange = (node: Node | AttributeNode) => {
        const corrected = this.correctedExprRanges.get(node)
        if (corrected) {
            return corrected
        }
        const { start, end } = node.position ?? {}
        return {
            start: this._byteOffsetToIndex(start?.offset),
            end: this._byteOffsetToIndex(end?.offset),
        }
    }

    initMixedVisitor = (): MixedVisitorAstro =>
        new MixedVisitor({
            mstr: this.mstr,
            vars: this.vars,
            getRange: this.getRange,
            isText: node => node.type === 'text',
            isComment: node => node.type === 'comment',
            leaveInPlace: node => [''].includes(node.type),
            isExpression: node => node.type === 'expression',
            getTextContent: node => node.value,
            getCommentData: node => node.value.trim(),
            canHaveChildren: node => nodesWithChildren.includes(node.type),
            visitFunc: (child, inCompoundText) => {
                const inCompoundTextPrev = this.inCompoundText
                this.inCompoundText = inCompoundText
                const childTxts = this.visitAs(child)
                this.inCompoundText = inCompoundTextPrev // restore
                return childTxts
            },
            visitExpressionTag: this.visitexpression,
            fullHeuristicDetails: this.fullHeuristicDetails,
            checkHeuristic: this.getHeuristicMessageType,
            index: this.index,
            wrapNested: (msgInfo, hasExprs, nestedRanges, lastChildEnd) => {
                let begin = `{${rtRenderFunc}({\nx: `
                if (this.inCompoundText) {
                    begin += `${this.vars().nestCtx},\nn: true`
                } else {
                    const index = this.index.get(getKey(msgInfo.msgStr, msgInfo.context))
                    begin += `${this.vars().rtCtx}(${index})`
                }
                if (nestedRanges.length > 0) {
                    for (const [i, [childStart, _, haveCtx]] of nestedRanges.entries()) {
                        let toAppend: string
                        if (i === 0) {
                            toAppend = `${begin},\nt: [`
                        } else {
                            toAppend = ', '
                        }
                        this.mstr.appendRight(childStart, `${toAppend}${haveCtx ? this.vars().nestCtx : '()'} => `)
                    }
                    begin = `]`
                }
                let end = '\n})}'
                if (hasExprs) {
                    begin += ',\na: ['
                    end = `]${end}`
                }
                this.mstr.appendLeft(lastChildEnd, begin)
                this.mstr.appendRight(lastChildEnd, end)
            },
        })

    _parseAndVisitExpr = (expr: string, startOffset: number, asScript = false): Message[] => {
        const [ast, comments] = (asScript ? parseScript : parseExpr)(expr)
        this.comments = comments
        this.mstr.offset = startOffset
        const msgs = this.visit(ast)
        this.mstr.offset = 0 // restore
        return msgs
    }

    visitexpression = (node: ExpressionNode): Message[] => {
        if (!node.children?.length) {
            return []
        }
        let expr = ''
        const msgs: Message[] = []
        const { start, end } = this.getRange(node)
        this._saveCorrectedRanges(node.children, end)
        for (const part of node.children) {
            if (part.type === 'text') {
                expr += part.value
                continue
            }
            msgs.push(...this.visitAs(part))
            const { start, end } = this.getRange(part)
            if (end === -1) console.log(part, node)
            expr += `"${' '.repeat(end - start)}"`
        }
        // Resolve export references in template expressions.
        // Only exact member chains (e.g. nav.title); compound expressions
        // like nav.title || 'fallback' fall through to the parser.
        // See the Export reference resolution section above for details.
        const exprTrimmed = expr.trim()
        if (this.exportRefs.has(exprTrimmed)) {
            const index = this.exportRefs.get(exprTrimmed)!
            this.mstr.update(start + 1, end - 1, `${this.vars().rtTrans}(${index})`)
            return msgs
        }
        msgs.push(...this._parseAndVisitExpr(expr, start + 1))
        return msgs
    }

    _visitChildren = (nodes: Node[]): Message[] =>
        this.mixedVisitor.visit({
            children: nodes,
            commentDirectives: this.commentDirectives,
            inCompoundText: this.inCompoundText,
            scope: 'markup',
            element: this.currentElement as string,
            useComponent: this.currentElement !== 'title',
        })

    visitFragmentNode = (node: FragmentNode): Message[] => this._visitChildren(node.children)

    visitelement = (node: ElementNode): Message[] => {
        const currentElement = this.currentElement
        this.currentElement = node.name
        const msgs: Message[] = []
        for (const attrib of node.attributes) {
            msgs.push(...this.visitAs(attrib))
        }
        const { end } = this.getRange(node)
        this._saveCorrectedRanges(node.children, end)
        msgs.push(...this._visitChildren(node.children))
        this.currentElement = currentElement
        return msgs
    }

    visitcomponent = (node: ComponentNode): Message[] => this.visitelement(node as unknown as ElementNode)

    'visitcustom-element' = (node: CustomElementNode): Message[] => this.visitelement(node as unknown as ElementNode)

    visitattribute = (node: AttributeNode): Message[] => {
        const heurBase: HeuristicDetailsBase = {
            scope: 'attribute',
            element: this.currentElement,
            attribute: node.name,
        }
        let { start } = this.getRange(node)
        if (node.kind === 'spread') {
            return this._parseAndVisitExpr(node.name, start)
        }
        if (node.kind !== 'empty') {
            start = this.content.indexOf('=', start) + 1
        }
        if (node.kind === 'quoted') {
            const [pass, msgInfo] = this.checkHeuristic(node.value, heurBase)
            if (!pass) {
                return []
            }
            this.mstr.update(start, start + node.value.length + 2, `{${this.literalRepl(msgInfo)}}`)
            return [msgInfo]
        }
        if (node.kind === 'expression') {
            heurBase.scope = 'script'
            start = this.content.indexOf(node.value, start)
            let expr = node.value
            if (expr.startsWith('...')) {
                start += 3
                expr = expr.slice(3)
            }
            // Resolve export references in attribute expressions.
            // Same exact-match limitation as visitexpression above.
            if (this.exportRefs.has(expr)) {
                const index = this.exportRefs.get(expr)!
                this.mstr.update(start, start + expr.length, `${this.vars().rtTrans}(${index})`)
                return []
            }
            return this._parseAndVisitExpr(expr, start)
        }
        return []
    }

    visittext = (node: TextNode): Message[] => {
        const [startWh, trimmed, endWh] = nonWhitespaceText(node.value)
        const [pass, msgInfo] = this.checkHeuristic(trimmed, {
            scope: 'markup',
            element: this.currentElement,
        })
        if (!pass) {
            return []
        }
        const { start, end } = this.getRange(node)
        this.mstr.update(start + startWh, end - endWh, `{${this.literalRepl(msgInfo)}}`)
        return [msgInfo]
    }

    visitfrontmatter = (node: FrontmatterNode): Message[] => {
        const { start } = this.getRange(node)
        this.frontMatterStart = this.content.indexOf('---', start) + 3
        return this._parseAndVisitExpr(node.value, this.frontMatterStart, true)
    }

    visitroot = (node: RootNode): Message[] => {
        // node.children can be undefined!
        const children = node.children ?? []
        this._saveCorrectedRanges(children, this.content.length)
        return this._visitChildren(children)
    }

    visitAs = (node: Node | AttributeNode | Estree.AnyNode): Message[] => this.visit(node as Estree.AnyNode)

    // ── Export reference resolution ────────────────────────────────────────
    //
    // Astro hoists "export const" to module scope where _w_runtime_ is
    // undefined, so we cannot mutate export declarations directly. Instead:
    //
    //   1. Extract strings into .po catalogs without mutating the export
    //   2. Record exportPath → catalogIndex (e.g. nav.title → 166)
    //   3. Substitute {nav.title} → {_w_runtime_(166)} in templates
    //
    // Step 3 runs safely in component scope where _w_runtime_ lives.
    //
    // Known limitations:
    //   - Only exact member expressions are matched (nav.title, not
    //     nav.title || 'fallback'). Complex expressions fall through to
    //     the normal parser.
    //   - Strings classified as URLs by the heuristic (starting with /)
    //     are blocked in script scope and not tracked. URL localization
    //     continues to use the existing URL handler.
    //   - visitProperty replicates base class logic rather than calling
    //     super because the base uses arrow-function class fields, which
    //     TypeScript does not allow super.x() dispatch on.
    override visitExportNamedDeclaration = (node: Estree.ExportNamedDeclaration): Message[] => {
        if (!node.declaration) return []
        if (node.declaration.type === 'VariableDeclaration') {
            const firstDecl = node.declaration.declarations[0]
            if (firstDecl?.id.type === 'Identifier') {
                this._exportBaseName = firstDecl.id.name
            }
        }
        this._inExportDecl = true
        this._exportPropStack = []
        const msgs = this.visit(node.declaration)
        this._inExportDecl = false
        this._exportBaseName = null
        return msgs
    }

    override visitExportDefaultDeclaration = this.visitExportNamedDeclaration

    override visitProperty = (node: Estree.Property): Message[] => {
        let propName: string | null = null
        if (this._inExportDecl) {
            if (node.key.type === 'Identifier') {
                propName = node.key.name
            } else if (node.key.type === 'Literal' && typeof node.key.value === 'string') {
                propName = node.key.value
            }
            if (propName) this._exportPropStack.push(propName)
        }
        // replicate base Transformer.visitProperty logic
        const msgs = this.visit(node.key)
        if (msgs.length && node.key.type === 'Literal' && typeof node.key.value === 'string' && !node.computed) {
            this.mstr.appendRight(node.key.start, '[')
            this.mstr.appendLeft(node.key.end, ']')
        }
        msgs.push(...this.visit(node.value))
        if (propName) this._exportPropStack.pop()
        return msgs
    }

    override visitLiteral = (node: Estree.Literal, heuristicDetailsBase?: HeuristicDetailsBase): Message[] => {
        if (typeof node.value !== 'string') return []
        const { start, end } = node
        const [pass, msgInfo] = this.checkHeuristic(node.value, heuristicDetailsBase ?? { scope: 'script' })
        if (!pass) return []
        if (this._inExportDecl) {
            if (this._exportBaseName) {
                const path = [this._exportBaseName, ...this._exportPropStack].join('.')
                const index = this.index.get(getKey(msgInfo.msgStr, msgInfo.context))
                this.exportRefs.set(path, index)
            }
            return [msgInfo] // extract for .po, do not mutate export source
        }
        this.mstr.update(start, end, this.literalRepl(msgInfo))
        return [msgInfo]
    }

    transformAs = async (): Promise<TransformOutput> => {
        const { ast } = await parse(this.content)
        const msgs = this.visitAs(ast)
        if (this.frontMatterStart == null) {
            this.mstr.appendLeft(0, '---\n')
            this.mstr.appendRight(0, '---\n')
        }
        const header = [`import ${rtRenderFunc} from "@wuchale/astro/runtime.js"`, this.initRuntime()].join('\n')
        return this.finalize(msgs, this.frontMatterStart ?? 0, header)
    }
}
