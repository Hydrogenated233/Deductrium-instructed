import {TypeParser, setTokenCategories} from '../v2/tt/parser.js';
import {attachBracketHighlight,fitBracketOverlay} from '../bracket-highlight.js';

const parser = new TypeParser();
const kinds = {类型: 'type', 构造: 'ctor', 解构: 'ind', 定义: 'def'};

export function colorUnlockedRules(rules, unlocked) {
    const names = {type: [], ctor: [], ind: [], def: []};
    for (const rule of rules) {
        const kind = kinds[rule.postfix];
        const head = rule.ast.nodes?.[0];
        const name = head?.type === 'var' ? head.name : null;
        if (kind && name && unlocked.has(rule.id) && !unlocked.has('// ' + name)) names[kind].push(name);
    }
    setTokenCategories(names);
}

function syntaxTokens(source) {
    parser.tokens = parser.tokenize(source);
    return parser.getTokens().map(({start,end,type})=>({start,end,className:'tt-token-'+type}));
}

export function attachTypeInputHighlight(source){
    return attachBracketHighlight(source,{overlayClass:'type-editor-colors',tokens:syntaxTokens,layout:fitBracketOverlay});
}

export function attachRowEditor(source) {
    source.className = 'type-source';
    source.rows = 1;
    source.spellcheck = false;
    source.wrap = 'soft';
    source.setAttribute('aria-label', '类型证明公式');
    let saved;
    const resize = () => {
        source.style.height = '0px';
        source.style.height = (source.scrollHeight + 2) + 'px';
    };
    attachBracketHighlight(source,{overlayClass:'type-source-colors',tokens:syntaxTokens,layout:resize});
    source.addEventListener('focus', () => {saved=source.value;});
    source.addEventListener('keydown', event => {
        if (event.isComposing) return;
        if (event.key === 'Escape') {
            event.preventDefault();
            source.value = saved ?? '';
            source.blur();
        } else if (event.key === 'Enter' && !event.shiftKey && !event.ctrlKey && !event.metaKey) {
            event.preventDefault();
            source.blur();
        }
    });
}

export function describeRow(output, status, detail) {
    output.className = 'tt-row-feedback ' + status;
    const labels = {ok: '✓ 已检查', error: '⚠ 检查失败', incomplete: '尚有待推断的项'};
    const label = document.createElement('span');
    label.textContent = labels[status];
    output.replaceChildren(label);
    if (detail) {
        const text = document.createElement('span');
        text.textContent = detail;
        output.append(text);
    }
}
