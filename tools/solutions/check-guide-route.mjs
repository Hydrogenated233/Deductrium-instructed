import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {buildLibrary,chapters,newBook} from '../../guided/course/library.mjs';
import {sections as fs,lessonFor as fsLesson} from '../../guided/content/logic/fs.mjs';
import {sections as tt,lessonFor as ttLesson} from '../../guided/content/types/tt.mjs';
import {groupSpecs} from '../../guided/content/curriculum.mjs';
import {numberSketches} from '../../guided/solutions/number-sketches.mjs';
import {typeSolutionFiles} from '../../guided/solutions/catalog.mjs';
import {planGuideRoute} from '../../guided/solutions/proof-route.mjs';
import {initialTools,hasProofTool,requiredProofTools,unlocksAfter} from '../../guided/course/proof-unlocks.mjs';
import {tolls,tollsFor,buyToll,canEnter,collectReward,buyHintStep,hintStepsFor} from '../../guided/course/economy.mjs';
import {mathematicalRewardsAfter} from '../../guided/course/achievements.mjs';

const json=async name=>JSON.parse(await readFile(new URL('../../guided/'+name+'.json',import.meta.url),'utf8'));
const [catalog,rewards,classic,partials,...types]=await Promise.all([
    'data/catalog','data/rewards','content/classic-walkthroughs','solutions/types/type-partials',
    ...typeSolutionFiles.map(s=>'solutions/types/'+s)
].map(json));
const library=buildLibrary(catalog,[...fs,...tt],fsLesson,ttLesson);
const solutions=Object.assign({},numberSketches,partials,...types);
for(const [line,parts] of Object.entries(classic)){
    solutions[line]={sections:parts,tools:parts.flatMap(p=>p.tools||[]),requires:parts.flatMap(p=>p.requires||[])};
}
const order=chapters.flatMap(ch=>library.byChapter.get(ch.id).flatMap(s=>groupSpecs[s.id].flatMap(g=>g.lines)));
const input={library,catalog,rewards,solutions,order};
const started=performance.now();
const route=planGuideRoute(input);
if(process.argv.includes('--profile'))console.log('planGuideRoute: '+(performance.now()-started).toFixed(1)+' ms');
assert.deepEqual(route,planGuideRoute(input),'同一套教材和攻略应产生相同顺序');
const definitionOwners=new Map([...library.byId.values()]
    .filter(q=>q.kind==='t:=').map(q=>[q.name.slice(2),q.sourceLine]));
const firstDefinitions=new Set();
const index=rows=>new Map(rows.flatMap(r=>[[r.id,r],[r.hash,r]]));
const native=index(rewards),tasks=index(catalog),book=newBook(),wallet=[[...initialTools],0,0,0],done=new Set();
const owns=id=>wallet[0].includes(id)||wallet[0].includes(native.get(id)?.hash);
const allowedTool=id=>id&&rewards.some(row=>row.name===id)&&!id.endsWith('-err-out')&&!/^(?:enable|disable)/.test(id);
const addTools=tools=>{
    const added=[];
    for(const id of tools)if(allowedTool(id)&&!owns(id)){wallet[0].push(id);added.push(id);}
    return added;
};
const funding=process.argv.includes('--hint-funding');
let buyingWallet=[[...initialTools],0,0,0];
const skippedHints=[];
let completedBuying=0;
let stoppedAtFee;
function quoteHints(q, beforeProof){
    const trial=[[...beforeProof[0]],...beforeProof.slice(1)];
    const levels=hintStepsFor(q);
    const gates=tolls.filter(gate=>gate.hintFor?.includes(q.sourceLine));
    try{
        for(const [index] of levels.entries()){
            buyHintStep(trial,'survival',q,index+1);
        }
        for(const gate of gates){
            buyToll(trial,'survival',gate.id,native,tasks);
        }
    }catch(error){
        const scheduledCost=levels.reduce((sum,level)=>sum+level.cost,0)+gates.reduce((sum,gate)=>sum+gate.cost,0);
        return {quote:{line:q.sourceLine,section:q.section,balance:beforeProof[1],scheduledCost,error:error.message}};
    }
    return {trial};
}
for(const step of route.steps){
    const {question:q,sourceLine:line}=step,record=solutions[line];
    assert(record?.sections?.length&&!record.refutation&&!q.challenge,'只计入有完整证明的普通题 '+line);
    assert(!done.has(line),'不能重复收取同一题的奖励 '+line);
    if(q.kind.startsWith('t'))for(const section of record.sections)for(const command of section.commands){
        const delimiter=command.indexOf(':=');
        if(delimiter<0)continue;
        const name=command.slice(0,delimiter).trim(),owner=definitionOwners.get(name);
        if(owner===undefined||firstDefinitions.has(name))continue;
        assert.equal(line,owner,'公用定义 '+name+' 应在它的定义题首次输入');
        firstDefinitions.add(name);
    }
    assert.equal(wallet[1],step.balanceBefore);
    assert(library.isOpen(library.sectionMap.get(q.section),book),'小节入口已打开 '+line);
    const refs=[...(library.namedInputs.get(q.id)||[]).map(q=>q.sourceLine),...(record.requires||[])];
    assert(refs.every(n=>done.has(n)),'只引用已证的练习 '+line);
    for(const purchase of step.purchases){
        const gate=tolls.find(item=>item.id===purchase.id);
        assert(gate);
        assert.equal(wallet[1],purchase.balanceBefore);
        assert.equal(purchase.cost,gate.cost);
        assert(wallet[1]>=gate.cost,'不能先用后面题的奖励 '+line);
        assert(buyToll(wallet,'survival',gate.id,native,tasks),'不能重复付款 '+gate.id);
        assert.deepEqual(addTools(gate.grants),purchase.grants);
        assert.equal(wallet[1],purchase.balanceAfter);
    }
    assert.equal(wallet[1],step.balanceBeforeProof);
    assert(tollsFor(q).every(gate=>canEnter(wallet,'survival',gate)),'练习入口可支付 '+line);
    for(const id of [...requiredProofTools(q),...(record.tools||[]).flat(Infinity)]){
        assert(hasProofTool(id,owns),'尚未解锁 '+id+' 就尝试 '+line);
    }
    if(funding&&!stoppedAtFee){
        // Follow the verified proof order and attempt each complete hint bundle
        // before collecting this exercise's reward. Skip an unaffordable bundle.
        for(const purchase of step.purchases){
            try{
                buyToll(buyingWallet,'survival',purchase.id,native,tasks);
                buyingWallet[0].push(...purchase.grants);
            }catch(error){
                stoppedAtFee={line,section:q.section,balance:buyingWallet[1],cost:purchase.cost,error:error.message};
                break;
            }
        }
        if(!stoppedAtFee){
            const {trial,quote}=quoteHints(q,buyingWallet);
            if(trial)buyingWallet=trial;
            else skippedHints.push(quote);
            buyingWallet[0].push(q.id,...step.grants);
            collectReward(buyingWallet,q);
            completedBuying++;
        }
    }
    done.add(line);
    book.passed.push(q.id);
    wallet[0].push(q.id);
    collectReward(wallet,q);
    assert.equal(wallet[1]-step.balanceBeforeProof,step.reward);
    assert.deepEqual(addTools([...unlocksAfter(q,done),...mathematicalRewardsAfter(q,new Set(book.passed))]),step.grants);
    assert.equal(wallet[1],step.balanceAfter);
}
if(funding){
    // This literal subset checks the marked curriculum keys. The economic
    // dependency closure and optional funding routes are in route-budgets.mjs.
    const keyQuestions=[...library.byId.values()].filter(q=>library.routeKeys.has(q.id));
    const keySolutions=Object.fromEntries(keyQuestions.map(q=>[q.sourceLine,solutions[q.sourceLine]]));
    const keyRoute=planGuideRoute({...input,solutions:keySolutions});
    const keyReached=new Set(keyRoute.steps.map(step=>step.sourceLine));
    console.log(JSON.stringify({hintFunding:{
        cumulativePurchases:{completed:completedBuying,balance:buyingWallet[1],spent:buyingWallet[2],skippedHints,stoppedAtFee},
        keyOnly:{proved:keyReached.size,total:keyQuestions.length,balance:keyRoute.state.balance,
            passed:[...keyReached],
            firstBlocked:keyRoute.blocked.slice(0,5).map(({question,sourceLine,prerequisites,tools,gates})=>({
                line:sourceLine,section:question.section,prerequisites,tools,gates
            })),
            noCompleteProof:keyQuestions.filter(q=>!keySolutions[q.sourceLine]?.sections?.length).map(q=>q.sourceLine),
            lockedSections:keyRoute.lockedSections.map(s=>s.id)}
    }}));
}
assert.equal(wallet[1],route.state.balance);
assert.equal(wallet[2],route.state.spent);
assert.equal(route.appendixAccess.size,route.partials.length+route.refuted.length+route.explorations.length);
for(const [line,access] of route.appendixAccess){
    assert(!done.has(line),'附录不得计入主路线 '+line);
    assert(access.prerequisites.every(n=>!done.has(n)));
    assert(access.tools.every(id=>!hasProofTool(id,owns)));
    assert(access.gates.every(id=>!canEnter(wallet,'survival',tolls.find(gate=>gate.id===id))));
    for(const fee of access.fees){
        assert(!canEnter(wallet,'survival',tolls.find(gate=>gate.id===fee.id)));
        assert.equal(fee.shortfall,Math.max(0,fee.cost-wallet[1]));
    }
}
if(route.appendixAccess.has(1359)&&!done.has(1350)){
    const access=route.appendixAccess.get(1359);
    assert.deepEqual(access.tools,['ttS3'],'1359 需要尚未取得的三维球面');
    assert(access.toolSources.find(({tool})=>tool==='ttS3').exercises.some(lines=>lines.includes(1350)));
    assert.deepEqual([...route.appendixAccess.values()].filter(row=>row.tools.includes('ttS3'))
        .map(row=>row.sourceLine),[1359],'只有使用三维球面的附录证明需要 ttS3');
}
if(route.appendixAccess.has(1356)){
    const access=route.appendixAccess.get(1356);
    assert.deepEqual([access.tools,access.prerequisites,access.gates],[[],[],[]]);
}
const appendixQuestion=route.partials.find(question=>partials[question.sourceLine]);
const paidToolGate=tolls.find(gate=>gate.grants.includes('omit-fn'));
if(appendixQuestion&&paidToolGate&&!owns('omit-fn')){
    const line=appendixQuestion.sourceLine;
    const variant={tools:['omit-fn'],partialSections:[]};
    const recipe={...solutions[line],alsoProved:[...(solutions[line].alsoProved||[]),variant]};
    const quote=planGuideRoute({...input,solutions:{...solutions,[line]:recipe}});
    assert.deepEqual(quote.state,route.state,'附录的额外收费条件不能改变主路线余额或解锁记录');
    assert.deepEqual(quote.steps,route.steps,'附录的额外收费条件不能改变主路线');
    const access=quote.appendixAccess.get(line);
    const fee=access.fees.find(fee=>fee.id===paidToolGate.id);
    assert(access.tools.includes('omit-fn')&&fee.tools.includes('omit-fn')&&!fee.entrance);
    assert.equal(fee.cost,paidToolGate.cost);
    assert.equal(fee.shortfall,0);
}
for(const q of route.partials){
    const entry=solutions[q.sourceLine];
    assert((entry?.lemmas?.length||entry?.partialSections?.length||entry?.insight?.length)&&entry.remaining?.length,'普通题缺少完整解答与缺口说明 '+q.sourceLine);
}
if(process.argv.includes('--state'))console.log(JSON.stringify({...route.state,locked:route.lockedSections.map(s=>s.id)}));
console.log('从零余额出发，按攻略的前置条件可完成 '+route.steps.length+' / '+(route.steps.length+route.blocked.length)+' 份普通题解，可进入 '+(library.sectionMap.size-route.lockedSections.length)+' / '+library.sectionMap.size+' 节。');
if(route.partials.length)console.log('仍缺完整解法的普通题：'+route.partials.map(q=>q.sourceLine).join('、'));
if(process.argv.includes('--details'))for(const step of route.blocked)console.log(step.sourceLine,step.question.section,JSON.stringify({tools:step.tools,prerequisites:step.prerequisites,gates:step.gates}));
if(process.argv.includes('--details'))for(const [line,{question,...access}] of route.appendixAccess){
    if(access.tools.length||access.prerequisites.length||access.gates.length)console.log('附录',line,JSON.stringify(access));
}
assert.deepEqual(route.lockedSections.map(s=>s.id),['arith-cuts','arith-limits'],'连续攻略中仍缺入口证明的小节');
assert.deepEqual(route.blocked.map(q=>q.sourceLine),[],'已有解法却无法取得其前置条件');
if(process.argv.includes('--require-complete'))assert.equal(route.partials.length,0,'仍有普通题缺少完整解法');
