// Regenerate the reader-facing comparison with the bundled map.
import assert from 'node:assert/strict';
import {mapLine} from './map-lines.mjs';
import {readFile,writeFile} from 'node:fs/promises';
import {buildLibrary,chapters} from '../../guided/course/library.mjs';
import {sections as fsSections,lessonFor as fsLesson} from '../../guided/content/logic/fs.mjs';
import {sections as ttSections,lessonFor as ttLesson} from '../../guided/content/types/tt.mjs';
import {constructions,constructionKinds,namesAfterProof,sourceLines} from '../../guided/content/constructions.mjs';
import {tollAudit} from '../../guided/content/toll-audit.mjs';
import {nativeTolls} from '../../guided/data/economy-map.mjs';
import {feeKind,hintStepsFor,tolls,workedHints} from '../../guided/course/economy.mjs';
import {mulZAssistance} from '../../guided/content/types/mulz-assistance.mjs';
import {mapData} from '../../original/deductrium-20261212/deductrium-main/js/hy/map.js';
import {allSources,checkBudgets,courseModel,routes,simulate,sourcesIncludingUpgrades} from '../course/route-budgets.mjs';

const catalog=JSON.parse(await readFile(new URL('../../guided/data/catalog.json',import.meta.url),'utf8'));
const sections=[...fsSections,...ttSections];
const book=buildLibrary(catalog,sections,fsLesson,ttLesson);
const byLine=new Map([...book.byId.values()].map(q=>[q.sourceLine,q]));
const source=mapData.split('\n');
const mapLink=line=>String(line)+(mapLine(line)===line?'':'（地图第 '+mapLine(line)+' 行）');
const cell=value=>String(value).replaceAll('|','\\|').replaceAll('\n',' ');
const row=(...cells)=>'| '+cells.map(cell).join(' | ')+' |';
const money=n=>n>=1e9?n/1e9+' kg':n>=1e6?n/1e6+' g':n>=1000?n/1000+' mg':n+' µg';
const qlinks=lines=>lines.map(n=>{
  assert(byLine.has(n),'没有收录的练习 '+n);
  return byLine.get(n).title+' '+mapLink(n);
}).join('、');
const byPrice=new Map(nativeTolls.map(g=>[g.sourceLine,g]));
assert.deepEqual(tollAudit.map(g=>g.sourceLine).sort((a,b)=>a-b),nativeTolls.map(g=>g.sourceLine));
for(const entry of constructions){
  assert(entry.kind in constructionKinds,entry.kind);
  assert(entry.reason&&entry.symbol&&Array.isArray(entry.tools));
  assert(sourceLines(entry).includes(entry.line));
  for(const n of sourceLines(entry))assert(byLine.has(n),'未找到构造题 '+n);
}
const fees=new Map(tolls.map(g=>[g.sourceLine,g]));
const tiers=mulZAssistance.levels;
const disposition={entry:'练习入口',tool:'工具与公理',hint:'选读提示',free:'随工具手册提供','lesson-hint':'随题付费讲解','merged-hint':'并入后续选读提示',proof:'由证明取得',merged:'通路合并或随教材提供',world:'仅涉及地图'};
const model=await courseModel();
checkBudgets(model);
const targets=allSources(model);
const keys=simulate(model,targets),all=simulate(model,targets,{openAll:true});
const funded=simulate(model,targets,{openAll:true,practice:true});
const upgrades=simulate(model,sourcesIncludingUpgrades(model),{openAll:true});
const singleHints=tolls.filter(g=>g.hint),ordinaryFees=tolls.filter(g=>!g.hint);
const ordinary=model.questions.filter(q=>!q.challenge);
const freeLessons=ordinary.filter(q=>!q.hints.length);
const hintPrices=steps=>steps.length===1?money(steps[0].cost):
  steps.map(step=>money(step.cost)).join('、')+'（合计 '+money(steps.reduce((sum,step)=>sum+step.cost,0))+'）';
const primeHints=hintStepsFor(byLine.get(780));
const sourceNote='题号沿用教材编号。与 2026-12-12 生存地图行号不同时，括号里另列地图行号。';
const generated='由[课程表生成脚本](../../tools/build/build-unlock-audit.mjs)生成。[更新方法](../engineering/项目结构与发布.md#更新课程对照表) · [返回首页](../../README.md)';
const report=[
  '# 推理素与收费','',
  '点书页右上角的「当前推理素」可按章查费用。想知道完成一道题能用哪些新符号，请查[构造与记号](构造与记号.md)。'+sourceNote,'',
  '[新档预算](#从零余额推进需要做多少选题) · [讲解价格](#选读讲解的价格) · [入口费用](#哪些练习入口需要推理素) · [原收费格](#原版的全部-'+nativeTolls.length+'-个收费格)','',
  '## 从零余额推进，需要做多少选题','',
  '只做关键题，可能凑不够开通下一项工具的钱。下面按学习目标分别计算。完成全部普通题的累计收入、合证奖励和「临界质量」的余量见[成就收支表](成就与连续攻略.md#为什么定在-450-g)。','',
  '统计从生存新档开始，把开节题、后题要用的工具和具名定义逐层追到来源。全书共涉及 '+all.plan.length+' 道来源题及其前置。先假设能免费到达这些题，把它们的所有原额奖励连同已满足条件的合证奖金都加起来，收入上限是 **'+money(all.planIncome)+'**。只去做这些来源，在路上至少要付 '+money(keys.planCost)+'，已经差 '+money(keys.planCost-keys.planIncome)+'。若还要打开其余普通练习用到的入口和工具，支出为 **'+money(all.planCost)+'**，差 **'+money(all.planCost-all.planIncome)+'**。这两个差额都没有计算提示、自动化或装饰费用。','',
  '即便顺手做完能授予数学工具或取得选购资格的普通来源题，连同它们的前置共 '+upgrades.plan.length+' 题，也只收入 '+money(upgrades.planIncome)+'。在全书各章之间穿插推进的模拟中，按必做路线会在像集记号前遇到缺口，补做'+qlinks(funded.extra)+'就能付清。单学一条分支时，可用的奖励和到达关口的次序都会变。','',
  row('新档目标','至目标的入口、工具和选购提示','模拟中另做几题','提交目标前的余额','目标本身的奖励'),row('---','---:','---:','---:','---:'),
  ...[...routes.map(([label,goals])=>[label,goals,false]),['素数无上界，读完强归纳讲解',[780],true],
    ['圆周的整数覆盖，选读沿路径传输的计算',[1271],true],['类型层整数乘法，读完三档提示',[1242],true]].map(([label,goals,hints])=>{
    const r=simulate(model,goals,{practice:true,hints});
    const step=r.ledger.find(e=>e.proof===goals[0]);
    assert(r.complete&&step);
    return row(label,money(r.spent),r.extra.length,money(step.balance-step.amount),money(step.amount));
  }),'',
  '表中每行独立从零起步，题数不能跨行相加。模拟先做可进入的前置题，再优先在路线涉及的章节找奖金接近缺口的普通练习。若这些练习的奖励太零散，可以跨章做题，或先完成一道能解锁较高奖励的证明。遇到已满足前置的小额入口，则按扣除门票后的净收入比较。模拟检查开放条件和收支。在项目根目录运行 `node tools/course/route-budgets.mjs` 可查看补做题号、支出和余额。','',
  '集合论的 20 mg 像集记号有具体用途。整数集是自然数对在商映射下的像。从任意 X∈ℤ 取出代表元、再证明两个整数的和仍在这个像里，都会用到像集的成员刻画。比较给定的两对代表元可以更早开始。验证第二投影后，教材从“坐标唯一”引入“一族非空集合中各选一个”的选择公理。排除 a∈{{a}} 的正则性练习保留 '+money(model.questions.find(q=>q.line===522).reward)+' 选做奖励。','',
  '单元素集等势的 1.1 g、素数无上界的 999 mg 和良序定理的 420 g 仍按原额在验证后发放。做到这些题，可用奖金补贴数系章节的入口。例题 '+mapLink(780)+' 的奖金在表中最后一列，只能在证明完成后花。','',
  '所有常规入口和工具合计 '+money(ordinaryFees.reduce((s,g)=>s+g.cost,0))+'，其中包括可以自由选购的定理包、自动计算和显示工具。入口须满足前置条件，付费后一次开通。提示是选购项目，只在购买时扣款，练习的通过条件由题面和工作台决定。对应原收费格的 '+singleHints.length+' 个选读讲解共 '+money(singleHints.reduce((s,g)=>s+g.cost,0))+'，整数乘法的三档提示另计 1 mg。已购提示可以反复读，旧档认领相应的收据。导回原版时保留实际支出。','',
  '第五章从整数的构造和运算开始。有理数加减与次序、有理数乘法、实数分割三个入口分别收 0.1 g、0.2 g、1 g。模拟先做第四章的非零公倍数与素数无上界，进入实数部分前再做第三章的单元素集等势。这里检查收支和工具。从分数到实数的 39 道普通题的证明见[数系证明与分表](数系证明与分表.md)。',''
];
const symbols=[
  '# 构造与记号','',
  '在教材中打开「定理与术语速查 → 查找工具的解锁方法 → 构造与记号」可按章检索。入口、工具和提示的价格另见[推理素与收费](推理素与收费.md)。'+sourceNote,'',
  '## 哪些证明能解锁记号','',
  '集合论中要分清三件事。存在性给出一个对象，外延性常用来说明两个候选对象相等。在商集上定义运算，还要说明更换代表元不会改变结果。类型层用 Σ 表达存在时，要给出一个对象，再证明它满足列出的条件，函数满足题给规律通常还不能推出这个函数唯一。','',
  '下表逐项标出每道题究竟做了什么。有些题后的公理和运算是课程接下来引入的工具。标为「随后学习的工具」时，可以在说明中查到该题实际证明的结论。',''
];
const named=constructions.filter(namesAfterProof);
symbols.push('共有 '+named.length+' 组以存在、唯一性、编码或良定义证明为来源，并授予后续可用记号的条目。一个条目可能给出多个记号，一组联合证明也可能含多道题。','');
for(const kind of ['unique','witness','well-defined']){
  symbols.push('- '+constructionKinds[kind]+'　'+named.filter(c=>c.kind===kind).map(c=>c.symbol+' '+mapLink(c.line)).join('、'));
}
symbols.push('');
for(const chapter of chapters){
  const chapterSections=sections.filter(s=>s.chapter===chapter.id);
  const items=chapterSections.flatMap(s=>constructions.filter(c=>byLine.get(c.line).section===s.id));
  if(!items.length)continue;
  symbols.push('## '+chapter.label+' · '+chapter.title,'',row('记号或对象','题目的作用','题号','数学依据与用途'),row('---','---','---','---'));
  for(const c of items)symbols.push(row(c.symbol,constructionKinds[c.kind],sourceLines(c).map(mapLink).join('、'),c.reason));
  symbols.push('');
}
report.push('## 选读讲解的价格','',
  '点开提示，先看本题的免费设问。生存模式的 '+ordinary.length+' 道普通题中，'+(ordinary.length-freeLessons.length)+' 道的具体做法按需购买，'+qlinks(freeLessons.map(q=>q.line))+' 的入门示范免费。'+(model.questions.length-ordinary.length)+' 道探索题可免费展开判断与理由。价格较低的讲解通常解决一次代入、一个分支或一次方向判断。较长的讲解参考实际展开的引理和所在章的原版收入。下表列出单独编写、单独定价的讲解。','',
  '有独立奖金时，先按本题奖金估价。一次代入、分步推导、关键构造和逐段详解通常分别取奖金的 50%、65%、80% 和 85%，再取整。没有独立奖金的题参考相近练习或同阶段的收费。原图单独出售同一提示时沿用原价。','',
  '每道提示都从零余额单独模拟，在目标题结算前付款。少数大奖题另按已能获得的收入定价。例如素数无上界的三档提示收费 '+hintPrices(primeHints)+'，先前公倍数题的 123.456 mg 能付清。良序定理的讲解可用对角线题的奖金购买。','',
  '同一节也会用不同的价格作参照。例如「给 4 的偶数证据」只要指出 evenss 两次分别接收哪个数字，收费 '+hintPrices(hintStepsFor(byLine.get(1059)))+'，比照的是 '+money(byPrice.get(1004).cost)+' 的原版单步提示。到「偶数与一半的等价」时，需要给出两个方向和往返证明，这份讲解收 '+hintPrices(hintStepsFor(byLine.get(1075)))+'，本题奖金为 '+money(model.questions.find(q=>q.line===1075).reward)+'。'+mapLink(1004)+'、'+mapLink(1059)+'、'+mapLink(1075),'',
  row('章节','题目','讲解','价格','原版定价参照'),row('---','---','---','---:','---'));
for(const section of sections){
  for(const q of book.bySection.get(section.id)){
    const hint=workedHints.find(h=>h.line===q.sourceLine)??(q.sourceLine>=2782?hintStepsFor(q)[0]:null);
    if(hint){
      const viaToll=hint.basis==='toll';
      const base=viaToll?byPrice.get(hint.reference).cost:model.questions.find(item=>item.line===hint.reference).reward;
      const label=viaToll?'原版收费':hint.reference===q.sourceLine?'本题奖金':'参照题奖金';
      report.push(row(section.title,qlinks([q.sourceLine]),hint.preview??hint.title,hintPrices(hintStepsFor(q)),
        label+' '+money(base)+' '+mapLink(hint.reference)+' × '+Math.round(100*hint.share)+'%（取整）'));
    }
  }
}
report.push('','## 哪些练习入口需要推理素','',
  '各入口一次开通。除此以外，有些题面会用到另外购买的工具。点击书页右上角的余额，展开相应项目，即可查到使用该权限的题目。','',
  row('课程入口','价格','开始练习','先决条件'),row('---','---:','---','---'));
for(const fee of tolls.filter(g=>g.lines.length)){
  const needs=[...(fee.after?.length?[qlinks(fee.after)]:[]),...(fee.requires?[fee.requires]:[])];
  report.push(row(fee.title,money(fee.cost),qlinks(fee.lines.slice(0,1)),needs.join('、')||'随所在小节开放'));
}
report.push('','## 原版的全部 '+nativeTolls.length+' 个收费格','',
  '按最终地图中实际生效的位置计数，同一处的原门名或坐标用于识别旧档。推理素不足 4 µg 时可进入的救济站只检查余额，不扣款，见 '+mapLink(97)+' 和 '+mapLink(103)+'。','',
  Object.entries(disposition).map(([key,title])=>title+' '+tollAudit.filter(g=>g.category===key).length+' 处').join('，')+'。整数乘法的三档提示合计为一个收费位置。','',
  row('原门行','原门位置或用途','原价','导学版处理','关联练习'),row('---','---','---:','---','---'));
for(const g of [...tollAudit].sort((a,b)=>a.sourceLine-b.sourceLine)){
  const original=byPrice.get(g.sourceLine),fee=fees.get(g.sourceLine);
  assert.match(source[mapLine(g.sourceLine)-1],/消耗推理素/);
  assert(g.category in disposition,g.category);
  let action=disposition[g.category]+'。';
  if(fee)action=feeKind(fee)+'「'+fee.title+'」，一次 '+money(fee.cost)+'。';
  else if(g.sourceLine===1241)action='整数乘法的选读提示，依次 '+tiers.map(t=>money(t.cost)).join('、')+'。';
  else if(g.category==='lesson-hint'){
    const [hint]=hintStepsFor(byLine.get(g.related[0]));
    action=disposition[g.category]+'，一次 '+money(hint.cost)+'。';
  }
  report.push(row(mapLink(g.sourceLine),g.title,money(original.cost),action+g.reason,qlinks(g.related)||'—'));
}
for(const [name,lines] of [['构造与记号',symbols],['推理素与收费',report]]){
  const output=lines.join('\n').trimEnd()+'\n\n'+generated+'\n';
  const path=new URL('../../docs/course/'+name+'.md',import.meta.url);
  if(process.argv.includes('--check'))assert.equal((await readFile(path,'utf8')).replaceAll('\r\n','\n'),output,name+'需要重新生成');
  else await writeFile(path,output);
}
console.log(constructions.length+' 条数学说明，'+nativeTolls.length+' 个原版收费格。');
