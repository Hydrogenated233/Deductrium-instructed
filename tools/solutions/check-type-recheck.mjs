import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {proofUnlocks,requiredProofTools} from '../../guided/course/proof-unlocks.mjs';
import {extensionalityTools,experiment} from '../../guided/engine/tools-for.mjs';
import {explorationFor} from '../../guided/content/explorations.mjs';
import {typeSolutionFiles} from '../../guided/solutions/catalog.mjs';

const guided=new URL('../../guided/',import.meta.url);
const read=path=>readFile(new URL(path,guided),'utf8');
const catalog=JSON.parse(await read('data/catalog.json'));
const entries=Object.assign({},...await Promise.all(typeSolutionFiles.map(async name=>
    JSON.parse(await read('solutions/types/'+name+'.json')))));
const markup=(await read('workbench.html')).replace(/<script\b[^>]*><\/script>/g,'');
const forceFull=process.argv.includes('--force-full');
const compareFull=process.argv.includes('--compare-full');
assert(!(forceFull&&compareFull),'对照检查会自行运行全量复算');
const selected=process.argv.slice(2).filter(arg=>!['--force-full','--compare-full'].includes(arg));
const lines=selected.length?selected.map(Number):[1069,1356,1359,1582];

function prepare(line){
    const question=catalog.find(item=>item.sourceLine===line),entry=entries[line];
    assert(question&&entry?.sections?.length,'缺少完整类型解答：'+line);
    assert(['t','t:='].includes(question.kind),'不是类型题：'+line);
    if(entry.refutation)assert(question.kind==='t'&&explorationFor(question),'反证只适用于类型探索题');
    const gated=proofUnlocks.filter(rule=>rule.lines.includes(line)).flatMap(rule=>rule.tools);
    const tools=[...new Set([...entry.priorTools||[],...entry.tools||[]])];
    const forbidden=tools.filter(tool=>gated.includes(tool)&&!requiredProofTools(question).includes(tool));
    assert.deepEqual(forbidden,[],line+' 使用尚未取得的奖励：'+forbidden.join(' '));
    const permitted=experiment(question)==='extensionality'?[...extensionalityTools(entry.route||'I')]:null;
    const commands=entry.sections.flatMap(section=>section.commands);
    const index=commands.findIndex(command=>command.includes(':='));
    assert(index>=0&&index<commands.length-1,line+' 需要一条可编辑的定义及后续证明行');
    return {line,question,commands,index,tools,permitted,forceFull,compareFull,route:entry.route,budget:entry.budget??10000,
        target:entry.refutation?'not ('+question.target+')':question.target};
}

async function setup({question,commands,index,tools,permitted,forceFull,compareFull,route,budget,target}){
    const {TTGui}=await import('/engine/tt/gui.js');
    const {Unlocks}=await import('/engine/unlocks.js');
    const {Core}=await import('/engine/tt/core.js');
    const {NotebookReplay}=await import('/engine/tt/notebook-replay.js');
    const gui=new TTGui(false,true),gate=new Unlocks();
    gate.ttGui=gui;
    gate.rewards=tools;
    for(const id of tools){
        if(/^(tt|ttrans|pred_succ|succ_pred|LEM|disable)/.test(id)&&(!permitted||permitted.includes(id)))gate.grant(id);
    }
    if(permitted){
        gui.unlock('eq.happly');
        gate.grant('disablefnext');
        gate.grant(route==='ua'?'disableI':'disableua');
    }
    gui.updateTypeList(gui.unlockedTypes);
    Core.timeout=budget;
    document.getElementById('panel-2').classList.add('show');
    const status=document.getElementById('tt-status'),retry=document.getElementById('retry');
    let complete;
    const replay=new NotebookReplay(gui,status,retry,()=>complete());
    const accepted=[];
    let reused=0;
    const accept=replay.accept.bind(replay);
    replay.accept=(run,...args)=>{
        const position=run.index;
        accept(run,...args);
        if(run.index===position+1){accepted.push(position);if(args[0].reused)reused++;}
    };
    gui.invalidateAfter=input=>replay.invalidate(gui.getInhabitatArray().indexOf(input));
    const initial=gui.getInhabitatArray();
    if(initial.length!==1||initial[0].value||gui.userDefinedConsts.length)throw Error('工作台非空');
    for(let count=1;count<commands.length;count++)gui.updateInhabitList(null,undefined,{focus:false});
    const rows=gui.getInhabitatArray();
    rows.forEach((row,pos)=>row.value=commands[pos]);

    function edit(broken){
        const input=rows[index],source=input.value;
        const split=source.indexOf(':=')+2;
        // Rename the first binder in the long proofs, preserving the term's type.
        const body=source.slice(split).trim();
        const alpha=/^(guideCancelFront|Fin)\s*:=/.test(source)
            ?body.replace('La:U.','Lcarrier:U.').replace(/\ba\b/g,'carrier')
            :'('+body+')';
        const replacement=source.slice(0,split)+' '+(broken?'true':alpha);
        input.parentElement.querySelector('.inhabitat-div').click();
        if(document.activeElement!==input)throw Error('未进入定义编辑状态');
        input.value=replacement;
        input.dispatchEvent(new Event('input',{bubbles:true}));
        input.blur();
        if(input.value!==replacement||!input.verifiedAst)throw Error('修改后的定义本身应通过检查：'+input.parentElement.textContent.slice(-320));
    }

    window.checkPhase=async phase=>{
        const first=phase==='initial',broken=phase==='negative';
        const previous=rows.map(row=>row.verifiedAst),sources=rows.map(row=>row.value);
        accepted.length=0;reused=0;
        // Discard the optional reuse cache to measure a complete recheck
        // after the same real edit. The worker and gate still run normally.
        if(forceFull)replay.checkedDefinitions=new WeakMap();
        const begin=performance.now();
        const done=new Promise(resolve=>{complete=resolve;});
        if(first){
            replay.invalidate(0);
            replay.setActive(true);
        }else edit(broken);
        const start=first?0:index+1;
        if(!rows.slice(start).every(row=>row.parentElement.classList.contains('pending')&&!row.verifiedAst))
            throw Error('未使待复核行的旧验证结果失效');
        let last=-1,progress=begin,timer;
        const stalled=new Promise((_,reject)=>{
            timer=setInterval(()=>{
                const current=replay.run?.index;
                if(current!==last){last=current;progress=performance.now();}
                if(!retry.hidden||performance.now()-progress>budget+30000)
                    reject(Error('后台复核中断或停滞：'+status.textContent));
            },1000);
        });
        try{await Promise.race([done,stalled]);}finally{clearInterval(timer);}
        const checked=performance.now();
        if(accepted.length!==rows.length-start||accepted.some((position,offset)=>position!==start+offset))
            throw Error('worker 未按顺序完成第 '+(start+1)+' 行起的复核：'+accepted.join(','));
        const failed=[];
        for(const [pos,row] of rows.entries()){
            const wrapper=row.parentElement;
            const detail=()=>('第 '+(pos+1)+' 行 '+row.value.slice(0,100)+'：'+wrapper.textContent.slice(-320));
            if(!first&&pos!==index&&row.value!==sources[pos])throw Error('未编辑的内容改变：'+detail());
            if(!row.classList.contains('hide')||wrapper.matches('.pending,.infering,.timed-out')||row.dataset.schematic)throw Error(detail());
            if(wrapper.classList.contains('error')){
                if(!broken||row.verifiedAst)throw Error(detail());
                failed.push(pos+1);
            }else if(!row.verifiedAst||(!first&&pos>=index&&previous[pos]===row.verifiedAst)){
                throw Error('缺少新的验证结果：'+detail());
            }
        }
        const gateStart=performance.now();
        const passed=question.kind==='t:='?gui.queryDefPuzzle(question.name.slice(2)):gui.queryType(target,true);
        const end=performance.now();
        if(passed===broken||gui.lastQueryReason?.includes('超时'))
            throw Error('判门结果异常：'+passed+' '+(gui.lastQueryReason||''));
        // Capture the syntax, inferred type and actual registered definition
        // outside the timed region. Ignore display properties and cyclic origins.
        const tree=node=>node?[node.type,node.name,node.bondVarId,node.nodes?.map(tree)]:null;
        const snapshot=compareFull?rows.map((row,i)=>{
            const ast=row.verifiedAst,def=gui.userDefinedConsts[i];
            return JSON.stringify([row.value,tree(ast),tree(ast?.checked),tree(ast?.nodes?.[0]?.checked),
                def?.[0],tree(def?.[1]),tree(def?.[2]?.type?.[0])]);
        }):undefined;
        return {snapshot,rows:rows.length,workerRows:accepted.length,reused,recomputed:accepted.length-reused+(first?0:1),verified:rows.length-failed.length,failed,passed,
            checkMs:Math.round(checked-begin),gateMs:Math.round(end-gateStart),totalMs:Math.round(end-begin)};
    };
}

async function run(browser,test){
    const context=await browser.newContext();
    try{
        await context.route('http://localhost/**',route=>{
            const path=new URL(route.request().url()).pathname.slice(1);
            if(!path)return route.fulfill({body:markup,contentType:'text/html;charset=utf-8'});
            if(!/\.(?:m?js|css)$/.test(path))return route.fulfill({status:404,body:''});
            return route.fulfill({path:fileURLToPath(new URL(path,guided)),
                contentType:path.endsWith('.css')?'text/css':'text/javascript;charset=utf-8'});
        });
        const page=await context.newPage();
        let workers=0;
        page.on('worker',worker=>{if(worker.url().endsWith('/tt/notebook-worker.js'))workers++;});
        const error=new Promise((_,reject)=>{
            page.once('pageerror',reject);
            page.once('crash',()=>reject(Error('类型工作台页面崩溃')));
        });
        await page.goto('http://localhost/');
        await Promise.race([page.evaluate(setup,test),error]);
        const observations=[];
        const phases=['initial','recheck'];
        if(test.line===1069)phases.push('negative');
        console.log(test.line,'rows',test.commands.length,'edit',test.index+1,test.commands[test.index].split(':=')[0].trim());
        for(const phase of phases){
            const before=workers;
            const result=await Promise.race([page.evaluate(name=>window.checkPhase(name),phase),error]);
            assert(workers>before,'没有启动笔记复核 worker');
            assert.equal(result.rows,test.commands.length);
            if(phase==='initial'||test.forceFull)assert.equal(result.reused,0);
            if(phase==='recheck'&&test.line===1069&&!test.forceFull)assert.equal(result.reused,1);
            if(phase==='negative')assert.deepEqual(result.failed,[3,4],'guideOdd 和引用它的判门行应失效');
            const {snapshot,...stats}=result;
            observations.push({snapshot,failed:result.failed,passed:result.passed});
            console.log(test.line,test.forceFull?'full':'incremental',phase,JSON.stringify(stats));
        }
        return observations;
    }finally{await context.close();}
}

const tests=lines.map(prepare);
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const browser=await chromium.launch({args:['--js-flags=--max-old-space-size=7168']});
try{
    for(const test of tests){
        const observed=await run(browser,test);
        if(!compareFull)continue;
        const full=await run(browser,{...test,forceFull:true});
        assert.equal(observed.length,full.length);
        for(const [i,phase] of full.entries()){
            assert.equal(observed[i].passed,phase.passed);
            assert.deepEqual(observed[i].failed,phase.failed);
            for(const [j,row] of phase.snapshot.entries())
                assert.equal(observed[i].snapshot[j],row,test.line+' 第 '+(i+1)+' 轮第 '+(j+1)+' 行复算结果不同');
        }
        console.log(test.line+' 逐行证明项、推断类型、登记的定义、失败行和验题结果一致。');
    }
}finally{await browser.close();}
