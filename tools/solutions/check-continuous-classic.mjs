import {recordedRule} from '../../guided/solutions/classic-commands.mjs';
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {readFile} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ClassicSheets} from '../../guided/engine/classic-sheets.js';
import {experiment} from '../../guided/engine/tools-for.mjs';
import {sections as formal,lessonFor as formalLesson} from '../../guided/content/logic/fs.mjs';
import {sections as types,lessonFor as typeLesson} from '../../guided/content/types/tt.mjs';
import {buildLibrary} from '../../guided/course/library.mjs';
import {assembleSolutions,typeSolutionFiles} from '../../guided/solutions/catalog.mjs';
import {buildContinuousGuide} from '../../guided/solutions/continuous-guide.mjs';
import {sharedRuleLabel} from '../../guided/solutions/classic-lemma-readings.mjs';
import {context} from '../fixtures/fs-fixtures.mjs';

const root=new URL('../../guided/',import.meta.url);
const json=async filename=>JSON.parse(await readFile(new URL(filename,root),'utf8'));
const [questions,rewards,proofs,partials,...typesByFile]=await Promise.all([
    json('data/catalog.json'),json('data/rewards.json'),json('content/classic-walkthroughs.json'),
    json('solutions/types/type-partials.json'),...typeSolutionFiles.map(name=>json('solutions/types/'+name+'.json')),
]);
const library=buildLibrary(questions,[...formal,...types],formalLesson,typeLesson);
const byLine=new Map(questions.map(q=>[q.sourceLine,q]));
const solutions=assembleSolutions(typesByFile,partials,proofs);
const guide=buildContinuousGuide(library,rewards,solutions);
const ordered=guide.order
    .filter(line=>proofs[line])
    .map(line=>({line,q:byLine.get(line),recipe:solutions[line]}));
assert.equal(ordered.length,Object.keys(proofs).length,'canonical order must cover every classic proof');
const continuous=new Map(ordered.map(entry=>[entry.line,guide.records[entry.line]]));
const ast=new ASTMgr();
const toolsOf=entry=>[...new Set(entry.recipe.sections.flatMap(sheet=>(sheet.tools||[]).flat()))];

function replay(entry,sections,prior){
    const {line,q}=entry;
    const gui=context(q,toolsOf(entry),undefined,true),fs=gui.formalSystem;
    const parser=gui.cmd.astparser=new ASTParser();
    gui.cmd.cmdBuffer=[];
    for(const [name,rule] of prior){
        fs.deductions[name]=rule;
        gui.addToDeductions(name);
    }
    const required=new Set(entry.recipe.sections.flatMap(s=>s.requires||[]));
    if(required.has(555)&&gui.deductions.includes('dX'))gui.addToDeductions('.Xi');
    if(gui.deductions.includes('d()pr')){
        if(required.has(564))gui.addToDeductions('.Pr1');
        if(required.has(565))gui.addToDeductions('.Pr2');
        if([555,559,564,565].every(n=>required.has(n))&&gui.deductions.includes('.Xi'))gui.addToDeductions('.X');
    }
    const recorded=new Map();
    for(const [part,sheet] of sections.entries()){
        fs.propositions=[];
        assert.equal(sheet.commands.length,sheet.results.length);
        for(const [i,command] of sheet.commands.entries()){
            try{
                const [cmd,name,...args]=command.split(' ');
                if(cmd==='mcpt'){
                    assert(gui.metarules.includes('cpt'));
                    const ruleName=recordedRule(command);
                    assert(ruleName&&!fs.deductions[ruleName]);
                    fs.metaCompleteTheorem(parser.parse(name),ruleName,'元规则生成*');
                    gui.addToDeductions(ruleName);
                    const rule=fs.deductions[ruleName];
                    assert.equal('录得 '+parser.stringifyTight(rule.value),sheet.results[i]);
                    recorded.set(ruleName,rule);
                    continue;
                }
                if(cmd==='m'){
                    assert(gui.unlockedMacro);
                    assert(!fs.deductions[name],'rule is already recorded');
                    fs.addMacro(name,'录制*');
                    gui.addToDeductions(name);
                    const rule=fs.deductions[name];
                    assert.equal('录得 '+parser.stringifyTight(rule.value),sheet.results[i]);
                    recorded.set(name,rule);
                    fs.propositions=[];
                    continue;
                }
                if(cmd==='hyp'){
                    assert(gui.unlockedMacro&&gui.unlockedHyp);
                    fs.addHypothese(parser.parse(name));
                }else{
                    assert.equal(cmd,'d');
                    const rule=gui.getDeduction(name);
                    assert(rule,'rule is unavailable');
                    const arity=rule.conditions.length;
                    fs.deduct({deductionIdx:name,conditionIdxs:args.slice(0,arity).map(Number),
                        replaceValues:args.slice(arity).map(v=>parser.parse(v))});
                }
                assert.equal(parser.stringifyTight(fs.propositions.at(-1).value),sheet.results[i]);
            }catch(error){
                throw Error(`${line}, sheet ${part+1}, row ${i+1}: ${command}\n${error}`);
            }
        }
    }
    const target=parser.parse(q.target);
    if(q.kind==='p')assert(ast.equal(fs.propositions.at(-1)?.value,target),`final row of ${line}`);
    else assert([...recorded.values()].some(rule=>ast.equal(rule.value,target)),`final rule of ${line}`);
    assert(ClassicSheets.prototype.check.call({gui,targets:new Map()},q),`gate ${line}`);
    return recorded;
}

const paste=process.argv.includes('--paste');
const timing=process.argv.includes('--timing')||paste;
const early=process.argv.includes('--early');
const numbers=process.argv.includes('--numbers')||timing&&!early;
if(!numbers)checkAllProofs();
function checkAllProofs(){
const notebook=new Map(),origins=new Map();
let rawRows=0,continuousRows=0,labelled=0;
for(const [line,plan] of continuous){
    for(const {name} of plan.exports){
        const source=plan.sections.find(sheet=>sheet.commands.some(cmd=>recordedRule(cmd)===name));
        assert(source,`${line} must print the recording for ${name}`);
        const statement=source.results[source.commands.findIndex(cmd=>recordedRule(cmd)===name)];
        assert(sharedRuleLabel(name,statement),`missing shared-rule label for ${name}: ${statement}`);
        labelled++;
    }
}
for(const entry of ordered){
    const {line,q,recipe}=entry;
    if(early&&line>=2785)continue;
    const recipeInNotebook=continuous.get(line);
    assert(recipeInNotebook,`missing continuous proof for ${line}`);
    const standalone=replay(entry,recipe.sections,new Map());
    for(const {name,line:origin} of recipeInNotebook.imports){
        assert.equal(origins.get(name),origin,`${line} imports ${name}`);
        assert(continuous.get(origin).exports.some(rule=>rule.name===name&&rule.line===origin));
    }
    if(experiment(q))assert.equal(recipeInNotebook.imports.length+recipeInNotebook.exports.length,0);
    const unmodified=recipeInNotebook.sections.length===recipe.sections.length&&
        recipeInNotebook.sections.every((sheet,index)=>sheet===recipe.sections[index]);
    const recorded=unmodified&&!recipeInNotebook.imports.length
        ?standalone:replay(entry,recipeInNotebook.sections,experiment(q)?new Map():notebook);
    for(const {name,line:origin} of recipeInNotebook.exports){
        assert.equal(origin,line);
        assert(recorded.has(name),`${line} must actually record ${name}`);
    }
    if(!experiment(q))for(const [name,rule] of recorded){
        notebook.set(name,rule);
        origins.set(name,line);
    }
    rawRows+=recipe.sections.reduce((total,sheet)=>total+sheet.commands.length,0);
    continuousRows+=recipeInNotebook.sections.reduce((total,sheet)=>total+sheet.commands.length,0);
}
assert.deepEqual(continuous.get(780).imports,[
    {name:'book775L43',line:775},{name:'bookInput779',line:779},{name:'book779L2',line:779},
]);
assert.deepEqual(continuous.get(779).sections.at(-1).commands.slice(-2),['m bookInput779','d bookInput779']);
assert(!proofs[779].some(sheet=>sheet.commands.includes('m bookInput779')));
assert(proofs[780].some(sheet=>sheet.commands.at(-1)==='m bookInput779'));
assert.equal(continuous.get(780).sections.length,2);
// Keep the short route visible in both the textbook and continuous guide.
for(const line of [460,494,463,505,663,666,1711]){
    for(const parts of [proofs[line],continuous.get(line).sections]){
        const commands=parts.flatMap(p=>p.commands);
        assert(commands.some(c=>/^d v*\.filter /.test(c)),'应直接使用已解锁的筛选规则 '+line);
    }
}
for(const line of [519,674,1732,770]){
    assert(continuous.get(line).sections.some(s=>s.commands.some(c=>c.startsWith('mcpt '))),'应当提取命题逻辑步骤 '+line);
}
const seven=continuous.get(777).sections;
assert(seven.some(sheet=>sheet.commands.includes('m bookSevenFactor')),'先证明 7 的因子分类');
assert(seven.at(-1).commands.some(cmd=>cmd.includes('bookSevenFactor')),'末表应当复用因子分类');
assert(seven.at(-1).commands.length<=60&&seven.reduce((sum,sheet)=>sum+sheet.commands.length,0)<800,'恢复逐一展开 2 到 6 的倍数会淹没主证明');
// The notebook collapses sources already covered by another cited proof.
for(const [line,proof] of continuous){
    const sources=new Set(proof.imports.map(rule=>rule.line)),covered=new Set();
    function earlier(id){
        for(const ref of continuous.get(id).imports){
            if(covered.has(ref.line))continue;
            covered.add(ref.line);
            earlier(ref.line);
        }
    }
    for(const id of sources)earlier(id);
    assert([...sources].filter(id=>!covered.has(id)).length<=3,'过多独立前题 '+line);
}
assert(continuous.get(505).imports.some(rule=>rule.line===504&&rule.name==='book504L1'));
console.log(`Verified ${ordered.filter(e=>!early||e.line<2785).length} classic gates, standalone and continuous (${rawRows} → ${continuousRows} rows)`);
console.log(`Verified labels for ${labelled} shared classic rules in canonical order`);
}
if(numbers||timing||process.argv.includes('--browser')){
    const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
    const browser=await chromium.launch(numbers?{args:['--js-flags=--max-old-space-size=7168']}:{});
    try{
        const page=await browser.newPage();
        const html=(await readFile(new URL('workbench.html',root),'utf8'))
            .replace('<script type="module" src="engine/bridge.js"></script>','');
        await page.route('http://classic.test/**',async route=>{
            const path=new URL(route.request().url()).pathname.slice(1);
            if(!path)return route.fulfill({body:html,contentType:'text/html;charset=utf-8'});
            if(!/\.[cm]?js$/.test(path))return route.fulfill({status:404,body:''});
            return route.fulfill({path:fileURLToPath(new URL(path,root)),contentType:'text/javascript;charset=utf-8'});
        });
        await page.goto('http://classic.test/');
        const selected=process.argv.slice(2).filter(s=>/^\d+$/.test(s)).map(Number);
        const stress=new Set(numbers||early?ordered.filter(e=>numbers?e.line>=2785:e.line<2785&&!experiment(e.q))
            .map(e=>e.line).filter(line=>!selected.length||selected.includes(line)):[775,777,779,780]);
        if(!stress.size)throw Error('没有匹配的数系攻略');
        if(numbers||timing)page.on('console',message=>console.log(message.text()));
        for(const line of stress)for(const origin of continuous.get(line).imports)stress.add(origin.line);
        const cases=ordered.filter(entry=>stress.has(entry.line))
            .map(entry=>({...continuous.get(entry.line),q:entry.q,tools:toolsOf(entry),prior:entry.recipe.sections.flatMap(s=>s.requires||[])}));
        const crashed=new Promise((_,reject)=>page.once('crash',()=>reject(Error('推理工作台页面崩溃'))));
        await Promise.race([crashed,page.evaluate(async ({entries,timing,paste})=>{
            const {createClassicGUI}=await import('/engine/classic-editor.js');
            const {ClassicSheets}=await import('/engine/classic-sheets.js');
            const {Unlocks}=await import('/engine/unlocks.js');
            const gui=createClassicGUI(false),sheets=new ClassicSheets(gui,null,()=>{});
            const grants=new Set(),unlock=new Unlocks();
            unlock.fsGui=gui;
            for(const {q,tools,sections,imports,exports,prior} of entries){
                for(const id of tools)if(!grants.has(id)){
                    grants.add(id);
                    unlock.rewards=[...grants];
                    unlock.grant(id);
                }
                // Same prerequisite checks as the separate proof validator.
                if(prior.includes(555))unlock.addRule('.Xi');
                if(prior.includes(564))unlock.addRule('.Pr1');
                if(prior.includes(565))unlock.addRule('.Pr2');
                if([555,559,564,565].every(n=>prior.includes(n)))unlock.addRule('.X');
                for(const {name} of imports){
                    if(!gui.getDeduction(name))throw Error('Unavailable import '+name);
                }
                const start=performance.now();
                let slow=-1,part,row,cmd,rows=0;
                for(const section of sections){
                    if(q.sourceLine>=2785)console.log(q.sourceLine,section.title);
                    sheets.add();
                    const individual=timing&&!paste;
                    const batch=individual?section.commands:[section.commands.join('\n')];
                    for(const [i,command] of batch.entries()){
                        gui.actionInput.value=command;
                        const previous=gui.getProps().length;
                        const before=performance.now();
                        gui.cmd.actionInputKeydown({key:'Enter',preventDefault(){}});
                        const elapsed=performance.now()-before;
                        rows+=individual?1:section.commands.length;
                        if(timing&&elapsed>slow){
                            slow=elapsed;part=section.title;row=i+1;cmd=command.slice(0,100);
                        }
                        const after=gui.actionInput.value.trim();
                        if(after||gui.cmd.cmdBuffer.includes('## error')||individual&&(/^(m|mcpt) /.test(command)?!gui.getDeduction(command.split(' ').at(-1)):gui.getProps().length!==previous+1)){
                            throw Error(q.sourceLine+' '+section.title+' '+(i+1)+' '+gui.hintText.textContent+' '+after.slice(0,150));
                        }
                    }
                }
                for(const {name} of exports){
                    if(!gui.getDeduction(name))throw Error('Unrecorded export '+name);
                }
                const checkAt=performance.now();
                if(!sheets.check(q))throw Error('Failed gate '+q.sourceLine);
                if(timing){
                    const end=performance.now();
                    console.log('TIMING '+JSON.stringify({line:q.sourceLine,pass:true,total:end-start,gate:end-checkAt,slow,part,row,cmd,rows,unit:paste?'sheet':'command'}));
                }
                if(q.sourceLine>=2785)console.log('通过',q.sourceLine);
            }
        },{entries:cases,timing,paste})]);
        console.log(early?'常规推理题通过，隔离实验另行核查。':numbers?'数系攻略已在同一个工作台逐表通过验题。':'Verified the prime and common-multiple proofs using the original editor and gate checks');
    }finally{await browser.close();}
}
