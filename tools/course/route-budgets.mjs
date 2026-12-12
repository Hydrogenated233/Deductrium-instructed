import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import {buildLibrary,chapters} from '../../guided/course/library.mjs';
import {sections as fs,lessonFor as fsLesson} from '../../guided/content/logic/fs.mjs';
import {sections as tt,lessonFor as ttLesson} from '../../guided/content/types/tt.mjs';
import {groupSpecs} from '../../guided/content/curriculum.mjs';
import {courseRequirements,hasProofTool,initialTools,proofUnlocks,requiredProofTools,visibleTools} from '../../guided/course/proof-unlocks.mjs';
import {compareFunding,hintStepsFor,rewardFor,tolls,tollsFor} from '../../guided/course/economy.mjs';
import {nativeRewardGroups} from '../../guided/data/economy-map.mjs';

export async function courseModel(){
  const catalog=JSON.parse(await readFile(new URL('../../guided/data/catalog.json',import.meta.url)));
  const book=buildLibrary(catalog,[...fs,...tt],fsLesson,ttLesson);
  const available=[...new Set([...initialTools,...proofUnlocks.flatMap(p=>p.tools),...tolls.flatMap(g=>g.grants)])];
  return {chapters,initialTools,proofUnlocks,tolls,rewardGroups:nativeRewardGroups,
    tools:Object.fromEntries(available.map(key=>[key,available.filter(id=>hasProofTool(key,t=>t===id))])),
    sections:[...book.sectionMap.values()].map(s=>({id:s.id,title:s.title,chapter:s.chapter,
      prereqs:book.prerequisites.get(s.id).map(id=>book.byId.get(id).sourceLine),
      order:groupSpecs[s.id].flatMap(g=>g.lines)})),
    questions:[...book.byId.values()].map(q=>({line:q.sourceLine,title:q.title,section:q.section,challenge:q.challenge,
      tools:requiredProofTools(q),inputs:(book.namedInputs.get(q.id)||[]).map(x=>x.sourceLine),
      reward:rewardFor(q)?.amount||0,fees:tollsFor(q).map(g=>g.sourceLine),
      hints:[...hintStepsFor(q),...tolls.filter(g=>g.hintFor?.includes(q.sourceLine))].map(h=>h.cost)}))};
}

export const routes=[
  ['录制推理宏',[45]],['一阶逻辑与换名',[403]],['构造无序对',[505]],
  ['整数加法的代表元无关性',[576]],['整数加法的封闭性',[578]],['从归纳到素数无上界',[780]],
  ['有理数的逆元',[2804]],['常值柯西数列',[2852]],
  ['自然数上的依赖检验类型',[1044]],['用 W 类型构造两棵可区分的树',[1092]],
  ['构造类型层整数乘法',[1242]],['圆周的整数覆盖',[1271]],['有限和的一般加法公式',[1572]]
];

// These four hints cost at least 100 mg. Use a specific earlier exercise in
// the same chapter and pay its normal prerequisites and entrances.
const highCostHintSources=new Map([[780,775],[649,1719],[653,649],[657,653]]);

// Close only over the requested goals, their required tools, named definitions and section gates.
// Pick the direct source for a tool, so buying a more powerful optional shortcut is never assumed.
export function simulate(model,targets,{practice=false,hints=false,openAll=false}={}){
  const questions=new Map(model.questions.map(q=>[q.line,q]));
  const sections=new Map(model.sections.map(s=>[s.id,s]));
  const fees=new Map(model.tolls.map(g=>[g.sourceLine,g]));
  const plan=new Set(),shopping=new Set(),plannedTools=new Set(model.initialTools);
  function needTool(id){
    if(plannedTools.has(id))return;
    plannedTools.add(id);
    const source=model.proofUnlocks.find(p=>p.tools.includes(id));
    if(source){source.lines.forEach(needQuestion);return}
    const fee=model.tolls.find(g=>g.grants.includes(id));
    if(!fee)throw Error('找不到工具来源 '+id);
    needFee(fee.sourceLine);
  }
  function needFee(line){
    if(shopping.has(line))return;
    shopping.add(line);
    const g=fees.get(line);
    (g.after||[]).forEach(needQuestion);
    if(g.requires)needTool(g.requires);
  }
  function needQuestion(line){
    if(plan.has(line))return;
    const q=questions.get(line);assert(q&&!q.challenge,'无效的必做题 '+line);
    plan.add(line);
    sections.get(q.section).prereqs.forEach(needQuestion);
    q.inputs.forEach(needQuestion);
    q.fees.forEach(needFee);
    q.tools.forEach(needTool);
  }
  targets.forEach(needQuestion);
  if(practice&&hints)for(const target of targets){
    const source=highCostHintSources.get(target);
    if(source!==undefined)needQuestion(source);
  }
  if(openAll)for(const gate of requirements(model).fees)needFee(gate.sourceLine);
  const funding=[];
  if(practice){
    if(shopping.has(2792)||shopping.has(2797))funding.push(775,780);
    if(shopping.has(2811))funding.push(1719);
    funding.forEach(needQuestion);
  }
  const targetSet=new Set(targets),done=new Set(),owned=new Set(model.initialTools),paid=new Set(),extra=[],ledger=[];
  const requiredChapters=new Set([...plan].map(line=>sections.get(questions.get(line).section).chapter));
  const order=model.sections.flatMap(s=>s.order).map(n=>questions.get(n));
  const bridgeLines=new Set([...model.sections.flatMap(s=>s.prereqs),...order.flatMap(q=>q.inputs),
    ...model.proofUnlocks.flatMap(u=>u.lines),...model.tolls.flatMap(g=>g.after||[])]);
  const accessible=id=>(model.tools[id]||[id]).some(t=>owned.has(t));
  const covers=(items,set)=>items.every(n=>set.has(n));
  const ready=(q,withGate,withProof)=>[...sections.get(q.section).prereqs,...q.inputs].every(n=>done.has(n)||n===withProof?.line)&&
    q.fees.every(n=>paid.has(n)||n===withGate?.sourceLine)&&
    q.tools.every(id=>accessible(id)||(model.tools[id]||[id]).some(t=>withGate?.grants.includes(t)||withProof?.tools.includes(t)));
  let balance=0,earned=0,spent=0;
  const groups=model.rewardGroups||[];
  function rewardNow(q,after){
    return q.reward+groups.filter(g=>g.lines.includes(q.line)&&g.lines.every(n=>n===q.line||n===after||done.has(n))).reduce((sum,g)=>sum+g.amount,0);
  }
  function prove(q){
    const amount=rewardNow(q);
    if(funding.includes(q.line)&&!targetSet.has(q.line)){extra.push(q.line);optionalIncome+=amount;}
    done.add(q.line);balance+=amount;earned+=amount;
    for(const p of model.proofUnlocks)if(p.lines.includes(q.line)&&covers(p.lines,done))p.tools.forEach(t=>owned.add(t));
    ledger.push({proof:q.line,amount,balance});
  }
  function charge(cost,fields){
    assert(balance>=cost);
    balance-=cost;spent+=cost;ledger.push({...fields,amount:-cost,balance});
  }
  const complete=()=>covers(targets,done)&&(!openAll||covers([...shopping],paid));
  let shortfall=0,blockedAt=null,optionalIncome=0;
  const shortages=[];
  for(;;){
    // Delay the last target until its chosen hints have been bought; never finance a hint with its own reward.
    const open=order.filter(q=>plan.has(q.line)&&!done.has(q.line)&&ready(q));
    const free=open.find(q=>!hints||!targetSet.has(q.line)||!q.hints.length||paid.has('h'+q.line));
    if(free){prove(free);continue}
    if(complete())break;
    const gates=[...shopping].filter(n=>!paid.has(n)).map(n=>fees.get(n))
      .filter(g=>covers(g.after||[],done)&&(!g.requires||accessible(g.requires)))
      .sort((a,b)=>a.cost-b.cost||a.sourceLine-b.sourceLine);
    const gate=gates[0],hint=open.find(q=>targetSet.has(q.line)&&q.hints.length);
    const cost=hint?hint.hints.reduce((s,n)=>s+n,0):gate?.cost;
    assert(cost,'路线存在未解释的依赖 '+[...plan].filter(n=>!done.has(n)).join('、'));
    if(balance>=cost){
      if(hint){paid.add('h'+hint.line);charge(cost,{hint:hint.line});continue}
      paid.add(gate.sourceLine);gate.grants.forEach(t=>owned.add(t));charge(cost,{gate:gate.sourceLine});continue;
    }
    shortfall=cost-balance;blockedAt=hint?'h'+hint.line:gate.sourceLine;
    shortages.push({at:blockedAt,balance,shortfall});
    if(!practice)break;
    // Fund the route with ordinary exercises. A late jackpot would hide earlier shortages.
    const practicePool=order.filter(q=>!plan.has(q.line)&&!done.has(q.line)&&!q.challenge&&rewardNow(q)>0&&rewardNow(q)<100000&&!q.section.includes('experiment'));
    const related=hint?.section||questions.get((gate.lines[0]||gate.near?.[0]||gate.after?.[0]))?.section;
    const chapter=sections.get(related)?.chapter;
    const rank=(q,entrance)=>({q,entrance,amount:rewardNow(q)-(entrance?.cost||0),
      sameChapter:sections.get(q.section).chapter===chapter});
    const openExercises=practicePool.filter(q=>ready(q)).map(q=>rank(q));
    const nearby=openExercises.filter(({q})=>requiredChapters.has(sections.get(q.section).chapter));
    const compare=(a,b)=>compareFunding(a,b,shortfall);
    let choice=nearby.sort(compare)[0]??openExercises.sort(compare)[0];
    if(!choice||choice.amount<shortfall/4){
      const entrances=model.tolls.filter(g=>!g.hint&&!paid.has(g.sourceLine)&&g.cost<=balance&&
        covers(g.after||[],done)&&(!g.requires||accessible(g.requires)));
      const behindEntrance=entrances.flatMap(g=>practicePool.filter(q=>!ready(q)&&ready(q,g)&&rewardNow(q)>g.cost)
        .map(q=>rank(q,g)));
      const candidates=[...openExercises,...behindEntrance];
      const useful=candidates.filter(c=>c.amount>=shortfall/4);
      // Try to cover the shortfall in a handful of exercises before settling for small payouts.
      // Use net proceeds so an entrance fee cannot make an exercise look more profitable.
      choice=useful.sort(compare)[0]??candidates.sort((a,b)=>b.amount-a.amount||compare(a,b))[0];
    }
    if(!choice||choice.amount<shortfall/4){
      const bridges=order.filter(q=>bridgeLines.has(q.line)&&!done.has(q.line)&&!plan.has(q.line)&&
        !q.challenge&&!q.section.includes('experiment')&&rewardNow(q)<100000&&ready(q));
      const bridgeChoices=bridges.flatMap(q=>{
        const tools=model.proofUnlocks.filter(u=>u.lines.includes(q.line)&&u.lines.every(n=>n===q.line||done.has(n)))
          .flatMap(u=>u.tools);
        const released=order.filter(candidate=>!candidate.challenge&&!candidate.section.includes('experiment')&&
          !plan.has(candidate.line)&&!done.has(candidate.line)&&candidate.line!==q.line&&!ready(candidate)&&
          ready(candidate,undefined,{line:q.line,tools}));
        return released.map(candidate=>({q,amount:(rewardNow(q)+rewardNow(candidate,q.line))/2,
          sameChapter:sections.get(candidate.section).chapter===chapter,reward:rewardNow(candidate,q.line)}));
      }).filter(c=>c.reward>0&&c.reward<100000&&c.amount>(choice?.amount||0));
      const bridge=bridgeChoices.sort(compare)[0]?.q??((!choice||choice.amount<shortfall/8)?bridges[0]:undefined);
      if(bridge){
        extra.push(bridge.line);optionalIncome+=rewardNow(bridge);prove(bridge);
        continue;
      }
    }
    if(!choice)break;
    const {q:exercise,entrance}=choice;
    if(entrance){
      paid.add(entrance.sourceLine);entrance.grants.forEach(t=>owned.add(t));charge(entrance.cost,{gate:entrance.sourceLine});
    }
    extra.push(exercise.line);optionalIncome+=rewardNow(exercise);prove(exercise);
  }
  assert.equal(balance,earned-spent);
  const planIncome=[...plan].reduce((sum,n)=>sum+questions.get(n).reward,0)+groups.filter(g=>covers(g.lines,plan)).reduce((s,g)=>s+g.amount,0);
  const planCost=[...shopping].reduce((sum,n)=>sum+fees.get(n).cost,0)+(hints?targets.flatMap(n=>questions.get(n).hints).reduce((s,n)=>s+n,0):0);
  return {complete:complete(),plan:[...plan],done:[...done],extra,optionalIncome,earned,spent,balance,planIncome,planCost,
    shortfall:complete()?0:shortfall,blockedAt:complete()?null:blockedAt,shortages,ledger};
}

function requirements(model){
  return courseRequirements(model.questions.filter(q=>!q.challenge).flatMap(q=>q.tools),model.tolls,model.proofUnlocks);
}
export function allSources(model){
  return [...new Set([...model.sections.flatMap(s=>s.prereqs),...model.questions.flatMap(q=>q.inputs),...requirements(model).proofs])];
}
export function sourcesIncludingUpgrades(model){
  const challenges=new Set(model.questions.filter(question=>question.challenge).map(question=>question.line));
  const toolSources=model.proofUnlocks.filter(p=>visibleTools(p.tools).length&&!p.lines.some(line=>challenges.has(line))).flatMap(p=>p.lines);
  const shopSources=model.tolls.filter(g=>!g.hint).flatMap(g=>g.after||[]);
  return [...new Set([...allSources(model),...toolSources,...shopSources])];
}
// Check both failure modes: compulsory income must not buy the whole course,
// and there must be a route funded by ordinary, already-available exercises.
export function checkBudgets(model){
  const regularFunding=event=>event.amount<100000||[775,780,1719].includes(event.proof);
  const targets=allSources(model);
  const upgrades=simulate(model,sourcesIncludingUpgrades(model),{openAll:true});
  assert(upgrades.planIncome<upgrades.planCost,'选购工具的前置题已足够负担全部练习的通行费');
  for(const openAll of [false,true]){
    const strict=simulate(model,targets,{openAll});
    assert(!strict.complete&&strict.planIncome<strict.planCost,'仅靠关键题即可负担所有解锁');
    const newFees=model.tolls.filter(gate=>gate.sourceLine>=2782).reduce((sum,gate)=>sum+gate.cost,0);
    assert(strict.planIncome>0.5*(strict.planCost-newFees),'旧课程多数支出都要靠选做补齐');
    for(const line of [522,657,780,1425,1719])assert(!strict.plan.includes(line),'选做题变成必要条件 '+line);
    const funded=simulate(model,targets,{openAll,practice:true});
    for(const line of [775,780,1719])assert(funded.done.includes(line)&&!strict.plan.includes(line),'新数系路线应能用可选题筹款 '+line);
    assert(funded.complete&&funded.extra.length>0&&funded.extra.length<targets.length/4,'正常选题路线未能适量补足差额');
    assert(funded.ledger.filter(e=>funded.extra.includes(e.proof)).every(regularFunding),'路线依赖未列明的大奖');
  }
  assert(simulate(model,[45]).complete,'新手录制第一个推理宏需要额外刷题');
  for(const [,goals] of routes){
    const funded=simulate(model,goals,{practice:true});
    assert(funded.complete,'已有选题仍无法到达 '+goals);
    assert(funded.ledger.filter(e=>funded.extra.includes(e.proof)).every(regularFunding),'入门路线依赖未列明的大奖 '+goals);
  }
  const basic=simulate(model,[1242],{practice:true}),helped=simulate(model,[1242],{practice:true,hints:true});
  assert(helped.complete&&basic.extra.length>0&&helped.extra.length>basic.extra.length);
  assert.equal(helped.spent-basic.spent,1000,'整数乘法全套提示单独计费');
  for(const q of model.questions.filter(q=>!q.challenge&&q.hints.length)){
    const withHint=simulate(model,[q.line],{practice:true,hints:true});
    assert(withHint.complete,'在提交前无法为本题讲解攒够推理素 '+q.line);
    const paid=withHint.ledger.findIndex(e=>e.hint===q.line);
    assert(paid>=0&&paid<withHint.ledger.findIndex(e=>e.proof===q.line),'提示依赖本题奖金 '+q.line);
    const source=highCostHintSources.get(q.line);
    if(source!==undefined){
      const earlier=withHint.ledger.findIndex(e=>e.proof===source);
      assert(earlier>=0&&earlier<paid,'高价提示的指定练习必须在付款前完成 '+q.line);
    }
    assert(withHint.ledger.filter(e=>withHint.extra.includes(e.proof)).every(regularFunding),'购买提示依赖未列明的奖励 '+q.line);
  }
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const m=process.argv[2]?JSON.parse(await readFile(process.argv[2])):await courseModel();
  if(!process.argv[2])checkBudgets(m);
  for(const [label,targets] of [...routes,['全书开节与记号来源',allSources(m)]]){
    for(const practice of [false,true]){
      const r=simulate(m,targets,{practice,openAll:label==='全书开节与记号来源'});
      console.log(label,practice?'可选做':'只做依赖',r.complete?'抵达':'受阻',r.done.length,r.extra.length,
        '收入',r.earned,'支出',r.spent,'余额',r.balance,'全程必做收入/开销',r.planIncome,r.planCost,'缺口',r.shortfall,'位置',r.blockedAt,'选题',r.extra.join(','));
    }
  }
}
