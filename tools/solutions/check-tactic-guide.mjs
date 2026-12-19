import {createRequire} from 'node:module';
import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import assert from 'node:assert/strict';
import {loadGuide} from '../../guided/solutions/catalog.mjs';
import {typeReferences} from '../../guided/solutions/continuous-type.mjs';
import {experiment} from '../../guided/engine/tools-for.mjs';
import {tolls} from '../../guided/course/economy.mjs';
import {initialTools} from '../../guided/course/proof-unlocks.mjs';

import {recipes,optionalTolls} from '../../guided/solutions/tactic-recipes.mjs';

const guided=new URL('../../guided/',import.meta.url);
globalThis.fetch=async url=>({ok:true,json:async()=>JSON.parse(readFileSync(new URL(url),'utf8'))});
const guide=await loadGuide();
const read=name=>readFileSync(new URL(name,guided),'utf8');
const markup=read('workbench.html').replace('<script type="module" src="engine/bridge.js"></script>','');
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const browser=await chromium.launch({args:['--js-flags=--max-old-space-size=7168']});
const page=await browser.newPage();
await page.route('http://localhost/**',async route=>{
    const name=new URL(route.request().url()).pathname.slice(1);
    if(!name)return route.fulfill({body:markup,contentType:'text/html;charset=utf-8'});
    if(!name.endsWith('.js')&&!name.endsWith('.mjs'))return route.fulfill({status:404,body:''});
    return route.fulfill({path:fileURLToPath(new URL(name,guided)),contentType:'text/javascript;charset=utf-8'});
});
await page.goto('http://localhost/');
await page.evaluate(async()=>{
    const {TTGui}=await import('/engine/tt/gui.js'),{Unlocks}=await import('/engine/unlocks.js');
    const {Assist}=await import('/engine/tt/assist.js'),{ASTParser}=await import('/engine/tt/astparser.js');
    const template=document.body.cloneNode(true),parser=new ASTParser();
    function show(t){
        const raw=parser.stringify(t,true);
        const text=raw.startsWith('(')&&raw.endsWith(')')&&t.type!=='apply'?raw.slice(1,-1):raw;
        return text.replace(/([→=+×≃▪])/g,' $1 ').replace(/([,:])/g,'$1 ');
    }
    let gui,gate;
    window.replay=({tools,q,rows,cmd,target,commands,keep})=>{
        if(!keep||!gui){
            document.body.replaceWith(template.cloneNode(true));
            Assist.disableMultipleApply=Assist.disableDestructConds=Assist.disableDestructEq=true;
            gui=new TTGui(false,true);
            gate=new Unlocks();
            gate.ttGui=gui;
            gate.rewards=[];
        }
        const grants=tools.filter(id=>!gate.rewards.includes(id));
        gate.rewards.push(...grants);
        for(const id of grants)if(/^(tt|ttrans|pred_succ|succ_pred|LEM|disable)/.test(id))gate.grant(id);
        gui.updateTypeList(gui.unlockedTypes);
        function assertValid(input){
            if(!input.verifiedAst||input.dataset.schematic||input.parentElement.classList.contains('infering'))
                throw Error(input.value.slice(0,65)+' '+input.parentElement.textContent.slice(-270));
        }
        function add(value){
            gui.updateInhabitList();
            const input=gui.getInhabitatArray().at(-1);
            input.value=value;
            input.onblur({batch:true});
            assertValid(input);
            return input;
        }
        let replaced=0;
        const trace=[];
        try{
            for(const row of rows){
                if(row!==cmd){add(row);continue;}
                replaced++;
                const input=add(target);
                input.parentElement.querySelector('[data-action="prove"]').click();
                if(!Array.isArray(gui.mode))throw Error(document.getElementById('tactic-hint').textContent);
                for(const command of commands){
                    const goals=gui.mode[0].goal;
                    trace.push({
                        context:(goals[0]?.context??[]).map(([key,t])=>key+' : '+show(t)).reverse(),
                        goals:goals.map(g=>show(g.type))
                    });
                    const box=document.getElementById('tactic-input');
                    box.value=command;
                    box.dispatchEvent(new KeyboardEvent('keydown',{key:'Enter',bubbles:true,cancelable:true}));
                    const error=document.getElementById('tactic-errmsg').textContent;
                    if(error||box.value)throw Error(command+' '+error);
                }
                if(gui.mode)throw Error('未完成');
                const out=gui.getInhabitatArray().at(-1);
                assertValid(out);
                const name=cmd.match(/^(\w+)\s*:=/)?.[1];
                if(name){
                    out.value=name+' := '+out.value;
                    out.onblur({batch:true});
                    assertValid(out);
                }
            }
            if(cmd&&replaced!==1)throw Error('未替换唯一一行');
            if(!(q.kind==='t:='?gui.queryDefPuzzle(q.name.slice(2)):gui.queryType(q.target,true)))throw Error('题目验关失败');
        }catch(e){return {error:String(e),trace};}
        return {trace};
    };
});

const grants=new Set(initialTools),defs=new Map();
const stages=new Map();
for(const step of guide.route.steps){
    const {sourceLine:line,question:q}=step;
    for(const buy of step.purchases)for(const t of buy.grants)grants.add(t);
    if(q.kind.startsWith('t')&&!experiment(q)){
        const rows=guide.records[line].sections?.flatMap(s=>s.commands)??[];
        const needed=new Set();
        // A single exercise only needs the earlier definitions its rows refer to.
        const prior=new Map(defs);
        function visit(row){
            for(const id of typeReferences(row)){
                const d=prior.get(id);
                if(d&&!needed.has(d)){needed.add(d);visit(d);}
            }
        }
        for(const row of rows){
            visit(row);
            const name=row.match(/^(\w+)\s*:=/)?.[1];
            if(name)defs.set(name,row);
        }
        const before=[...prior.values()].filter(row=>needed.has(row));
        stages.set(line,{tools:[...grants],q,rows,before});
    }
    for(const t of step.grants)grants.add(t);
}

const keep=process.argv.includes('--notebook'),write=process.argv.includes('--write');
const upgraded=process.argv.includes('--upgraded');
const file=new URL('solutions/tactic-traces.mjs',guided);
const results={},purchased=new Set();
let total=0,failures=0,replayed=0;
try{
    for(const [line,{tools,q,rows,before}] of stages){
        const recipe=recipes[line];
        if(!recipe&&!keep)continue;
        if(!recipe&&!rows.length)continue;
        const step=guide.stepByLine.get(line);
        const extra=recipe?optionalTolls(recipe):[];
        if(!keep)purchased.clear();
        for(const id of extra){
            const toll=tolls.find(t=>t.sourceLine===id);
            assert(toll.after?.every(l=>guide.stepByLine.get(l).number<step.number)??true);
            purchased.add(id);
        }
        const optional=tolls.filter(t=>purchased.has(t.sourceLine));
        assert(step.balanceBeforeProof>=optional.reduce((n,t)=>n+t.cost,0),line+' 可选工具余额不足');
        const commands=recipe?[...recipe.steps.map(([c])=>c),'qed']:[];
        const cmd=recipe?rows.at(-1):null;
        if(recipe){
            assert(q.kind==='t'&&cmd,line+' 须替代本题最后一行');
            assert(recipe.title&&recipe.steps.every(([c,b,w])=>c&&b&&w),line+' 缺少命令、分支或讲解');
        }
        const {error,trace}=await page.evaluate(o=>window.replay(o),{
            tools:[...tools,...optional.flatMap(t=>t.grants),...(upgraded?['ttelimcond','ttapply2']:[])],
            q,rows:keep?rows:[...before,...rows],
            cmd,target:q.target,commands,keep
        });
        if(error){
            console.error(line,error,trace.at(-1));
            failures++;
            if(keep)break;
            continue;
        }
        replayed++;
        if(recipe){
            assert.equal(trace.length,commands.length);
            assert.equal(trace.at(-1).goals.length,0);
            results[line]={cmd,trace};
            total+=trace.length;
        }
    }
    assert.equal(failures,0);
    assert.equal(Object.keys(results).length,Object.keys(recipes).length);
    const content='// 由 node tools/solutions/check-tactic-guide.mjs --write 从工作台生成。\nexport const traces={\n'+
        Object.entries(results).map(([line,r])=>'    '+line+':'+JSON.stringify(r)).join(',\n')+'\n};\n';
    if(write&&!keep&&!upgraded)writeFileSync(file,content);
    else assert(readFileSync(file,'utf8')===content,'目标或分支变化，请重新检查示范');
    console.log('Verified '+Object.keys(results).length+' assistant proofs, '+total+' steps, '+replayed+' gates');
}finally{await browser.close();}
