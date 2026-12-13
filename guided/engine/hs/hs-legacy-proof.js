import {ASTMgr} from '../fs/astmgr.js';
import {ASTParser} from '../fs/astparser.js';
import {SavesParser} from '../fs/savesparser.js';
import {NodeType} from '../v2/asttype.js';

const ast = new ASTMgr();
const parser = new ASTParser();
const codec = new SavesParser();
const symbols = new Map(Object.entries({
    '\\/':'|', '/\\':'&', '\\a':'V', '\\e':'E', '\\e!':'E!', '\\c':'<', '\\d':'/|',
    '\\u':'U', '\\i':'I', '\\x':'X', '\\\\':'\\', '\\<=':'<=', '\\>=':'>=',
    'ℕ':'N', 'ℤ':'Z', 'ℚ':'Q', 'ℝ':'R', 'ω':'omega', 'pr1':'Pr1', 'pr2':'Pr2',
    'pow':'Pow', 'union':'Union', '()':'(', '{}':'{'
}));
const operators = new Set(['>', '<>', '~', '|', '&', 'V', 'E', 'E!', '=', '@', '<', '/|',
    'U', 'I', 'X', '\\', '<=', '>=', '+', '-', '*', '/']);
export function legacyAst(n) {
    const name = symbols.get(n.name) ?? n.name;
    if ([NodeType.ATOM_ITEM, NodeType.ATOM_VAR, NodeType.ATOM_WFF].includes(n.type)) {
        const atom = n.name === '{}' ? '{}' : n.type === NodeType.ATOM_WFF && /^[A-Z]$/.test(name) ? name.toLowerCase() : name;
        return {type:'replvar', name:atom};
    }
    const nodes = n.nodes.map(legacyAst);
    if (n.type === NodeType.SEP) return {type:'sym', name:'{|', nodes};
    if (![NodeType.LOGIC, NodeType.QUANT, NodeType.FN, NodeType.PRED].includes(n.type))
        throw new Error('这条表达式无法转换成可重放的记号');
    return {type:operators.has(name) ? 'sym' : 'fn', name, nodes};
}

// Match against the *old* schema. Parameter names and even their numbering
// can differ between kernels. The legacy kernel makes the final decision.
function match(pattern, value, bindings) {
    if (pattern.type === 'replvar' && pattern.name.startsWith('$')) {
        const bound = bindings.get(pattern.name);
        if (bound) return ast.equal(bound, value);
        bindings.set(pattern.name, value);
        return true;
    }
    return pattern.type === value.type && pattern.name === value.name &&
        pattern.nodes?.length === value.nodes?.length &&
        (pattern.nodes || []).every((child,i) => match(child, value.nodes[i], bindings));
}

// Return native serialized propositions only when every row of the selected
// sheet replays in order, using the player's available classic rules.
// A null result asks the caller to keep the original workspace in the save.
export function projectLegacyProof(modernProps, classicGui) {
    if (!modernProps?.length) return null;
    const fs = Object.create(classicGui.formalSystem);
    fs.deductions = {...fs.deductions};
    fs.propositions = [];
    fs.checkingBinders = new Set();
    const gui = Object.create(classicGui);
    gui.formalSystem = fs;
    const indices = new Map();
    function replay(props) {
        for (const prop of props) {
            if (prop.from.type === 'f') {
                if (!replay(prop.children)) return false;
                continue;
            }
            if (prop.from.type !== 'h' && prop.from.type !== 'd') return false;
            const expected = legacyAst(prop.ast);
            if (!ast.equal(expected, parser.parse(parser.stringifyTight(expected)))) return false;
            if (prop.from.type === 'h') {
                fs.addHypothese(expected);
            } else {
                const step = prop.from.data;
                const name = step.deduction.toString();
                const rule = gui.getDeduction(name);
                const conditions = step.conditions.map(p => indices.get(p));
                if (!rule || conditions.length !== rule.conditions.length || conditions.includes(undefined)) return false;
                const bindings = new Map();
                if (!match(rule.conclusion, expected, bindings) ||
                    !conditions.every((j,i) => match(rule.conditions[i], fs.propositions[j].value, bindings))) return false;
                const values = rule.replaceNames.map(v => bindings.get(v));
                if (values.includes(undefined)) return false;
                fs.deduct({deductionIdx:name, conditionIdxs:conditions, replaceValues:values});
            }
            if (!ast.equal(fs.propositions.at(-1).value, expected)) return false;
            indices.set(prop, fs.propositions.length-1);
        }
        return true;
    }
    try {
        return replay(modernProps) && fs.propositions.length ? fs.propositions.map(p => codec.serializeProposition(p)) : null;
    } catch {
        return null;
    }
}

// Add compatible player-recorded rules to an *export copy*. A dependent may
// precede its helper after the player rearranges their library. Resolve that
// dependency first, and never replace an existing save entry or folder.
export function projectLegacyRules(candidates, classicGui, fsData) {
    const gui=Object.create(classicGui),fs=Object.create(classicGui.formalSystem);
    gui.formalSystem=fs;
    gui.deductions=[...classicGui.deductions];
    fs.deductions={...fs.deductions};
    fs.checkingBinders=new Set();
    fs.propositions=[];
    const rules=new Map(candidates),visited=new Set();
    function project(name){
        if(visited.has(name)||Object.hasOwn(fs.deductions,name)||Object.hasOwn(fsData[4],name))return;
        visited.add(name);
        const rule=rules.get(name);
        // The old serializer discards rule names starting with a fast-rule
        // operator. Keep such macros in the embedded notebook.
        if(!rule?.step?.length||rule.error||rule.assertions.length||/^[.<>cuve]|[,:;\s]/.test(name))return;
        function dependencies(props){
            for(const p of props){
                if(p.children)dependencies(p.children);
                if(p.from.type==='d'){
                    const id=p.from.data.deduction.toString();
                    if(rules.has(id))project(id);
                }
            }
        }
        dependencies(rule.step);
        const rows=projectLegacyProof(rule.step,gui);
        if(!rows)return;
        try{
            fs.propositions=rows.map(row=>codec.deserializeProposition(row));
            fs.addMacro(name,'录制*');
            const recorded=fs.deductions[name];
            if(!ast.equal(recorded.conclusion,legacyAst(rule.conclusion))||
                recorded.conditions.length!==rule.conditions.length||
                !recorded.conditions.every((c,i)=>ast.equal(c,legacyAst(rule.conditions[i])))){
                delete fs.deductions[name];
                return;
            }
            fsData[4][name]=codec.serializeDeduction(recorded);
            if(!fsData[5].includes(name))fsData[5].push(name);
            gui.deductions.push(name);
        }catch{delete fs.deductions[name]}
    }
    for(const name of rules.keys())project(name);
    return gui;
}
