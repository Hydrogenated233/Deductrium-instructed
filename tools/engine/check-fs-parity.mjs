import assert from 'node:assert/strict';
import {readFile,readdir} from 'node:fs/promises';
import {langMgr} from '../../original/deductrium-20261212/deductrium-main/js/lang.js';
import {Unlocks} from '../../guided/engine/unlocks.js';
import {supportRules,toolsFor} from '../fixtures/proof-fixture-tools.mjs';
import {walkthroughPacksFor} from '../../guided/content/logic/theorem-packs.mjs';
import {LegacyCodec} from '../../guided/engine/legacy-codec.js';

const root=new URL('../../',import.meta.url);
const original=new URL('original/deductrium-20261212/deductrium-main/js/fs/',root);
const guided=new URL('guided/engine/fs/',root);
const json=async name=>JSON.parse(await readFile(new URL('guided/data/'+name+'.json',root),'utf8'));
const [catalog,fixtures]=await Promise.all([json('catalog'),json('milestones')]);
const questions=catalog.filter(q=>q.kind==='p'||q.kind==='d');
langMgr.lang='zh';

// Compare the shipped programs that the browser imports. Only normalize line
// endings and the developer-tools source map comment removed from the copy.
const coreFiles=['astparser','astmgr','assertion','metarule','proof','formalsystem','initial','savesparser'];
for(const name of coreFiles){
    const sources=await Promise.all([original,guided].map(async base=>{
        const source=await readFile(new URL(name+'.js',base),'utf8');
        return source.replaceAll('\r\n','\n').replace(/\/\/# sourceMappingURL=[^\n]+\s*$/,'').trimEnd();
    }));
    assert.equal(sources[1],sources[0],'Proof logic changed in '+name);
}
async function runtime(base){
    const [{ASTParser},{ASTMgr},{FSGui},{initFormalSystem},{SavesParser}]=await Promise.all(
        ['astparser','astmgr','gui','initial','savesparser'].map(name=>import(new URL(name+'.js',base)))
    );
    return {parser:new ASTParser(),ast:new ASTMgr(),writer:new SavesParser(),FSGui,initFormalSystem};
}
const [upstream,edition]=await Promise.all([runtime(original),runtime(guided)]);

// Only the available tools are shared. Each side creates its own axioms,
// generated deductions, parser and proof state from its actual JS modules.
globalThis.document={getElementById:()=>({classList:{remove(){}}})};
function workspace(runtime,q){
    const {fs,arrD}=runtime.initFormalSystem(false);
    const gui=Object.create(runtime.FSGui.prototype);
    Object.assign(gui,{formalSystem:fs,deductions:arrD,metarules:[],skipRendering:true,cmd:{cmdBuffer:[]},onchangeOmitNF(){}});
    const unlock=new Unlocks();
    const rewards=[...toolsFor(q),...walkthroughPacksFor(q)];
    Object.assign(unlock,{fsGui:gui,rewards});
    for(const id of rewards)unlock.grant(id);
    for(const id of supportRules(q))if(!gui.deductions.includes(id))gui.addToDeductions(id);
    return gui;
}
function run(runtime,q,steps){
    const gui=workspace(runtime,q),fs=gui.formalSystem;
    const target=runtime.parser.parse(q.target);
    if(q.kind==='d')for(const hyp of target.nodes[0].nodes)fs.addHypothese(hyp);
    for(const [name,conditionIdxs,args] of steps){
        assert(gui.getDeduction(name),'Rule unavailable at '+q.sourceLine+': '+name);
        fs.deduct({deductionIdx:name,conditionIdxs,replaceValues:args.map(s=>runtime.parser.parse(s))});
    }
    assert(runtime.ast.equal(fs.propositions.at(-1).value,q.kind==='d'?target.nodes[1].nodes[0]:target));
    const name=fs.addMacro('ParityFixture','录制*');
    const macro=fs.deductions[name];
    if(q.kind==='d')assert(runtime.ast.equal(macro.value,target));
    const rows=fs.propositions,save=runtime.writer.serialize(gui);
    // entr keeps an expansion in fs.propositions and the actual workspace in
    // its first stack frame. Saving inside that view must preserve the latter.
    gui.cmd.cmdBuffer=['entr',name,rows];
    fs.expandMacroWithDefaultValue(name);
    assert.notEqual(rows,fs.propositions);
    assert.equal(runtime.writer.serialize(gui),save,'Saved macro preview instead of the active proof');
    return {rows,macro,save,expanded:fs.propositions};
}
for(const q of questions)assert.deepEqual(edition.parser.parse(q.target),upstream.parser.parse(q.target),q.id);
const byLine=new Map(questions.map(q=>[q.sourceLine,q]));
let stepCount=0;
for(const [line,steps] of Object.entries(fixtures)){
    const q=byLine.get(Number(line));
    assert.deepEqual(run(edition,q,steps),run(upstream,q,steps),'First disagreement in fixture '+line);
    stepCount+=steps.length;
}

function rejections(runtime){
    const fs=runtime.initFormalSystem(true).fs, parse=s=>runtime.parser.parse(s);
    fs.addHypothese(parse('p>q'));fs.addHypothese(parse('r'));
    const deduct=(deductionIdx,conditionIdxs,terms)=>fs.deduct({deductionIdx,conditionIdxs,replaceValues:terms.map(parse)});
    const invalid=[
        ()=>deduct('mp',[0,1],[]),                 // inconsistent match for p
        ()=>deduct('mp',[0,99],[]),                // missing premise
        ()=>deduct('a6',[],['x=x','x']),           // x must not occur free
        ()=>deduct('a4',[],['x','Vy:(x=y)','y']), // substitution captures y
        ()=>fs.metaCompleteTheorem(parse('p>q'),'Invalid','元规则生成*'),
    ];
    return invalid.map(attempt=>{
        let error;
        try{attempt()}catch(e){error=String(e)}
        assert(error,'Accepted an invalid proof step');
        assert.equal(fs.propositions.length,2,'Rejected step appended a proof line');
        return error;
    });
}
assert.deepEqual(rejections(edition),rejections(upstream));

// Open saved macros the same way the native "entr" command does. A
// default argument vector may be rejected by a side condition; compare that
// outcome too, without claiming it decides the rule's general usability.
const saveDir=new URL('saves/',root);
const filename=(await readdir(saveDir)).find(name=>name.endsWith('.txt'));
const raw=await readFile(new URL(filename,saveDir),'utf8');
const fsData=JSON.parse(new LegacyCodec('survival').deserializeStr(raw.trim()).split('-(=)-')[2]);
function restoreRules(runtime){
    const fs=runtime.initFormalSystem(false).fs;
    runtime.writer.deserializeArr(fs,structuredClone(fsData));
    return fs;
}
function expand(fs,name){
    const originalRules={...fs.deductions},flags=fs.fastmetarules,rows=fs.propositions;
    try{
        fs.fastmetarules='cvuqe><:#zZQRR'; // native FSCmd.execExpand
        fs.expandMacroWithDefaultValue(name);
        return {rows:fs.propositions};
    }catch(e){
        return {error:String(e)};
    }finally{
        fs.deductions=originalRules;fs.propositions=rows;fs.fastmetarules=flags;
    }
}
const oldFs=restoreRules(upstream),newFs=restoreRules(edition);
const macros=Object.entries(fsData.at(-3)).filter(([,d])=>d[2]?.length);
const previewAll=process.argv.includes('--expand-save');
const sample=new Set(macros.filter(([name])=>!name.includes(':')).slice(0,7).map(([name])=>name));
let expanded=0;
const refused=[];
for(const [name] of macros){
    assert.deepEqual(newFs.deductions[name],oldFs.deductions[name],'Saved deduction changed: '+name);
    if(!previewAll&&!sample.has(name))continue;
    const expected=expand(oldFs,name);
    assert.deepEqual(expand(newFs,name),expected,'Saved macro expansion changed: '+name);
    if(expected.rows)expanded++;
    else refused.push(name);
}
console.log('FS parity: '+coreFiles.length+' matching runtime modules, '+questions.length+' parsed targets, '+Object.keys(fixtures).length+' proofs, '+stepCount+' steps, recorded macros and save sections, 5 matched rejections.');
console.log('Original save: '+macros.length+' restored macro bodies compared; '+expanded+' matching expansions, matching rejections: '+(refused.join(', ')||'none')+'.');
