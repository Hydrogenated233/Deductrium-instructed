import {initFormalSystem} from '../fs/initial.js';
import {SavesParser} from '../fs/savesparser.js';
import {ASTParser} from '../fs/astparser.js';
import {ASTMgr} from '../fs/astmgr.js';

export function savedStepFormulae({name,fs:saved,rule}){
    const {fs}=initFormalSystem(false);
    new SavesParser().deserializeArr(fs,JSON.parse(saved));
    fs.deductions[name]=rule;
    // Same inspection permissions as the original game's macro preview.
    // The worker has an isolated system and cannot register a live rule.
    fs.fastmetarules='cvuqe><:#zZQRR';
    fs.expandMacroWithDefaultValue(name);
    const parser=new ASTParser();
    const derived=fs.propositions.slice(rule.conditions.length);
    const last=derived.at(-1)?.value;
    if(!last||!new ASTMgr().equal(last,rule.conclusion)){
        const found=last?parser.stringifyTight(last):'没有推导行';
        throw Error('按存档步骤算出的末行是 '+found+'。记录的规则结论是 '+parser.stringifyTight(rule.conclusion)+'。');
    }
    return derived.map(p=>parser.stringifyTight(p.value));
}

if(typeof WorkerGlobalScope!=='undefined'&&self instanceof WorkerGlobalScope){
    self.onmessage=({data})=>{
        try{self.postMessage({formulae:savedStepFormulae(data)})}
        catch(e){self.postMessage({error:String(e?.message||e)})}
    };
}
