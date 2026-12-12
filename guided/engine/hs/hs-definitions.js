import {ASTMgr} from '../fs/astmgr.js';
import {HSParser} from '../v2/hs/core/parser.js';
import {initialCreativeRules} from '../v2/hs/core/initial.js';
import {translateClassicFormula} from './hs-import-classic.js';
import {legacyAst} from './hs-legacy-proof.js';

const kinds = {
    c:{title:'常数', prefix:'dc', method:'metaNewConstant'},
    f:{title:'函数', prefix:'df', method:'metaNewFunction'},
    prd:{title:'谓词', prefix:'dv', method:'metaNewVerb'}
};
const atom = name => ({type:'replvar',name});
const ast = new ASTMgr();
// A later chapter may introduce this symbol even before it is visible on
// the shelf. Reserve function and predicate heads from the entire curriculum.
const reservedHeads = new Set(Array.from(initialCreativeRules.matchAll(/\b([a-z][a-z0-9_]*)\(/g),m => m[1]));
function some(node, test) {
    return Boolean(node && (test(node) || node.nodes?.some(child => some(child,test))));
}
function readFormula(text) {
    const parser = new HSParser(), result = parser.parse(text,'wff');
    if (!result || parser.token !== undefined) throw Error('请填写一个完整的公式。');
    result.checkWFF();
    return legacyAst(result);
}

function checkNames(d, fs) {
    const {kind,symbol,params,variable,body} = d;
    if (!kinds[kind]) throw Error('请选择定义的种类。');
    if (kind === 'c') {
        if (!/^(?:_[a-z0-9_]+|[\p{Script=Han}][\p{Script=Han}a-z0-9_]*)$/u.test(symbol))
            throw Error('常数名请用中文，或以下划线开头，例如“空元”或“_zero”。小写字母开头的项在证明表中是变量。');
    } else if (!/^[a-z][a-z0-9_]*$/.test(symbol)) throw Error('函数和谓词名请用小写字母开头，例如 apart。');
    if (reservedHeads.has(symbol) || fs.consts.has(symbol) || fs.verbs.has(symbol) || fs.fns.has(symbol))
        throw Error('这个符号已经有含义，请换一个新名字。');
    const occurrence = n => n.name === symbol && n.type === (kind === 'c' ? 'replvar' : 'fn');
    if (Object.values(fs.deductions).some(rule => some(rule.value,occurrence)) || fs.propositions.some(row => some(row.value,occurrence)))
        throw Error('已有公式使用这个符号，请换一个尚未出现的名字。');
    if (kind !== 'c' && !params.length) throw Error('请至少填写一个输入变量。');
    const vars = kind === 'prd' ? params : [...params,variable];
    if (vars.some(v => !/^[a-z][a-z0-9_]*$/.test(v)) || new Set(vars).size !== vars.length)
        throw Error('请为每个位置填写不同的小写变量名。');
    if (vars.includes(symbol) || some(body,node => node.name === symbol))
        throw Error('定义式中不能使用正在定义的名字。');
    if (some(body,node => ['V','E','E!','{|','|}'].includes(node.name) && vars.includes(node.nodes?.[0]?.name)))
        throw Error('定义式里有量词或集合表达式重复绑定了输入变量或所求变量。请把里面的约束变量换个名字。');
}

// The old kernel has a shared assertion checker. Keep its language signature
// bound to the sandbox copy during validation and restore it on every exit.
function derive(fs,d) {
    checkNames(d,fs);
    const copy = Object.create(fs);
    copy.deductions = {...fs.deductions};
    const signature = ['consts','fns','verbs'], previous = signature.map(key => fs.assert[key]);
    for (const key of signature) copy[key] = fs.assert[key] = new Set(fs[key]);
    try {
        const {kind,symbol,params,variable,body} = d;
        const args = kind === 'prd' ? [atom(symbol),body,params.map(atom)] : [atom(symbol),atom(variable),body];
        if (kind === 'f') args.push(params.map(atom));
        const id = copy[kinds[kind].method](structuredClone(args),'元规则生成*');
        const rule = copy.deductions[id];
        // A lowercase classic constant can be quantified in HS. Check all
        // constants in the resulting formula, including earlier definitions.
        some(rule.conclusion,node => {
            if (node.type !== 'replvar' || !copy.consts.has(node.name)) return false;
            const spelling = translateClassicFormula(node,true);
            if (/^[a-z$#]/.test(spelling)) throw Error('常数 '+node.name+' 在证明表中会被读成变量。');
            return false;
        });
        const formula = translateClassicFormula(rule.conclusion);
        const check = new HSParser().parse(formula,'wff');
        check.checkWFF();
        return {id,rule,formula,line:id+':ax:⊢'+formula};
    } finally {
        signature.forEach((key,i) => { fs.assert[key] = previous[i]; });
    }
}

function descriptor(id,rule) {
    const kind = Object.keys(kinds).find(k => id.startsWith(kinds[k].prefix));
    if (!kind) return;
    const symbol = id.slice(2);
    let statement = rule.conclusion;
    if (kind !== 'prd') {
        if (statement?.name !== '>') return;
        statement = statement.nodes[0];
    }
    while (statement?.name === 'V') statement = statement.nodes[1];
    if (kind === 'prd' ? statement?.name !== '<>' : statement?.name !== 'E') return;
    const params = [];
    if (kind !== 'c') {
        const found = some(rule.conclusion,n => {
            if (n.type !== 'fn' || n.name !== symbol || !n.nodes?.every(v => v.type === 'replvar')) return false;
            params.push(...n.nodes.map(v => v.name));
            return true;
        });
        if (!found) return;
    }
    return {kind,symbol,params,variable:kind === 'prd' ? '' : statement.nodes[0].name,body:statement.nodes[1]};
}

function mark(fs,d,value) {
    fs[d.kind === 'c' ? 'consts' : d.kind === 'f' ? 'fns' : 'verbs'].add(d.symbol);
    fs.deductions[value.id] = value.rule;
}

function restore(gui) {
    const values = [], skipped = [];
    if (!gui) return {values,skipped};
    const fs = gui.formalSystem, candidates = new Map(), invalidSymbols = new Set();
    for (const id of gui.deductions) {
        const rule = fs.deductions[id];
        if (!rule || rule.steps?.length || !rule.from.endsWith('*') || !/^d[cfv]/.test(id)) continue;
        const d = descriptor(id,rule);
        if (d) candidates.set(d.symbol,{id,rule,d});
        else {
            invalidSymbols.add(id.slice(2));
            skipped.push(id+'：保存的规则与该种定义的形式不符。');
        }
    }
    if (!candidates.size) return {values,skipped};
    const scratch = Object.create(fs);
    scratch.propositions = [];
    scratch.deductions = Object.fromEntries(Object.entries(fs.deductions).filter(([,r]) => !r.from.endsWith('*')));
    for (const key of ['consts','fns','verbs'])
        scratch[key] = new Set([...fs[key]].filter(name => !candidates.has(name) && !invalidSymbols.has(name)));
    const done = new Set(), visiting = new Set();
    function replay({id,rule,d}) {
        if (done.has(d.symbol)) return;
        if (visiting.has(d.symbol)) throw Error('符号的定义相互引用。');
        visiting.add(d.symbol);
        try {
            some(d.body,n => {
                if (invalidSymbols.has(n.name)) throw Error('所用符号 '+n.name+' 的定义未通过核验。');
                const dep = candidates.get(n.name);
                if (dep) replay(dep);
                return false;
            });
            const value = derive(scratch,d);
            if (!ast.equal(rule.value,value.rule.value) || value.id !== id)
                throw Error('保存的规则与重新生成的定义式不符。');
            mark(scratch,d,value);
            done.add(d.symbol); values.push(value);
        } finally { visiting.delete(d.symbol); }
    }
    for (const candidate of candidates.values()) {
        try { replay(candidate); } catch (e) { skipped.push(candidate.id+'：'+(e.message || e)); }
    }
    return {values,skipped};
}

function nativeUses(hs,symbol) {
    const has = node => some(node,n => n.name === symbol);
    for (const r of hs.hilbertSystem.rules.values())
        if (has(r.conclusion) || r.conditions.some(has)) return true;
    const inRows = rows => rows.some(r => has(r.ast) || r.children && inRows(r.children));
    return inRows(hs.hilbertSystem.props) || hs.getSheetGui().sheets.some(s => inRows(s.ctx.props));
}

export function prepareDefinitions(classic) {
    const {values,skipped} = restore(classic);
    const enabled = (hs,kind) => Boolean(classic && (!hs.survivalAccess || hs.survivalAccess.rewards.has('m'+kind)));
    function create(hs,d) {
        if (!enabled(hs,d.kind)) throw Error('这项定义工具尚未解锁。');
        if (hs.navigator.active || hs.cmdEngine.isExecuting()) throw Error('请先结束当前的命令或证明浏览。');
        if (nativeUses(hs,d.symbol)) throw Error('已有公式使用这个符号，请换一个尚未出现的名字。');
        const fs = classic.formalSystem, value = derive(fs,d);
        if (hs.hilbertSystem.rules.has(value.id) || Object.hasOwn(fs.deductions,value.id))
            throw Error('规则库里已有同名规则。');
        const length = hs.ruleList.length;
        try {
            hs.addRules(value.line,{refresh:false});
            const checked = hs.hilbertSystem.rules.get(value.id);
            if (!checked || checked.error || checked.toString() !== '⊢'+value.formula) throw Error('定义式无法在证明表中完整读回。');
            hs.serde.builtinInstances.set(value.id,checked);
        } catch (e) {
            hs.ruleList.splice(length);
            hs.hilbertSystem.rules.delete(value.id);
            throw e;
        }
        mark(fs,d,value);
        classic.deductions.push(value.id);
        hs.ruleListView.refresh();
        return value;
    }
    function attach(hs,onchange) {
        const button = document.getElementById('define-symbol'), dialog = document.getElementById('definition-dialog');
        const form = dialog.querySelector('form'), fields = form.elements, message = form.querySelector('[role=status]');
        const refresh = () => {
            const kindsAvailable = Object.keys(kinds).filter(kind => enabled(hs,kind));
            button.hidden = !kindsAvailable.length && !skipped.length;
            const previous = fields.kind.value;
            fields.kind.replaceChildren(...kindsAvailable.map(k => new Option(kinds[k].title,k)));
            if (kindsAvailable.includes(previous)) fields.kind.value = previous;
            form.hidden = !kindsAvailable.length;
            fields.kind.onchange();
        };
        fields.kind.onchange = () => {
            const k = fields.kind.value;
            fields.params.parentElement.hidden = k === 'c';
            fields.variable.parentElement.hidden = k === 'prd';
            fields.symbol.placeholder = k === 'c' ? '例如 空元 或 _zero' : '例如 apart';
        };
        button.onclick = () => {
            message.textContent = '';
            refresh();
            dialog.showModal();
        };
        dialog.querySelector('.close-definition').onclick = () => dialog.close();
        if (skipped.length) dialog.querySelector('.definition-skipped').textContent = '下列定义暂时无法用于推理。'+skipped.join('；');
        form.onsubmit = event => {
            event.preventDefault();
            try {
                const kind = fields.kind.value;
                const params = kind === 'c' ? [] : fields.params.value.trim().split(/[,，\s]+/).filter(Boolean);
                const result = create(hs,{kind,params,symbol:fields.symbol.value.trim(),variable:fields.variable.value.trim(),body:readFormula(fields.body.value)});
                dialog.close(); form.reset();
                const search = document.getElementById('rule-search');
                search.value = result.id; search.dispatchEvent(new Event('input'));
                document.getElementById('rule-status').textContent = '已加入规则库。'+result.id+'　⊢'+result.formula;
                onchange?.();
            } catch (e) { message.textContent = e.message || String(e); }
        };
        refresh();
        return refresh;
    }
    return {rules:values.map(v => v.line).join('\n'),attach};
}
