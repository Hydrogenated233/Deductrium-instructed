// Integration test using an isolated Chromium profile and the two real web frontends.
import assert from 'node:assert/strict';
import {readFile,readdir} from 'node:fs/promises';
import {createServer} from 'node:http';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import {setTimeout as delay} from 'node:timers/promises';
import {LegacyCodec} from '../../guided/engine/legacy-codec.js';
import {requiredProofTools} from '../../guided/course/proof-unlocks.mjs';
import {hintStepsFor,workedHints} from '../../guided/course/economy.mjs';
import {nativeRewardGroups} from '../../guided/data/economy-map.mjs';
import {reflectionQuestions} from '../../guided/content/questions/reflection-questions.mjs';
import {questionStatement} from '../../guided/content/statements/statements.mjs';
import {lessonFor as typeLesson} from '../../guided/content/types/tt.mjs';
import {checkRuleManager} from './check-rule-manager.mjs';
import {checkProgress} from '../course/check-progress.mjs';
import {checkBookScroll} from './check-book-scroll.mjs';
const root=fileURLToPath(new URL('../../',import.meta.url));
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const mime={'.html':'text/html','.css':'text/css','.mjs':'text/javascript','.js':'text/javascript','.json':'application/json'};
const server=createServer(async(req,res)=>{
  try{
    const url=new URL(req.url,'http://localhost'),base=url.pathname.startsWith('/original/')?path.join(root,'original','deductrium-20261212','deductrium-main'):path.join(root,'guided');
    const sub=url.pathname.replace(/^\/(original\/)?/,'')||'index.html',file=path.resolve(base,decodeURIComponent(sub));
    const rel=path.relative(base,file);if(rel.startsWith('..')||path.isAbsolute(rel))throw Error();
    const data=await readFile(file);res.writeHead(200,{'Content-Type':(mime[path.extname(file)]||'text/plain')+'; charset=utf-8'});res.end(data);
  }catch{res.writeHead(404);res.end()}
});
await new Promise(r=>server.listen(0,'127.0.0.1',r));
const base='http://127.0.0.1:'+server.address().port;
let browser;
async function until(fn,desc,max=50000){
  const end=Date.now()+max;let last;
  do{try{last=await fn();if(last)return last}catch(e){last=e}await delay(160)}while(Date.now()<end);
  throw Error('超时 '+desc+' '+String(last));
}
try{
  browser=await chromium.launch({headless:true});
  const page=await browser.newPage({viewport:{width:1520,height:950}}),errors=[];
  page.on('pageerror',error=>{errors.push(error.message);console.error(error.message)});
  const run=expression=>page.evaluate(expression);
  const home=()=>until(()=>run("document.getElementById('sync')?.textContent==='已保存到本机' && !!document.querySelector('#engine')?.contentDocument?.querySelector('#action-input')"),'导学本地存档就绪');
  const click=selector=>run('document.querySelector('+JSON.stringify(selector)+').click()');
  const waitText=(selector,value,max)=>until(()=>run('document.querySelector('+JSON.stringify(selector)+')?.textContent.includes('+JSON.stringify(value)+')'),selector+': '+value,max);
  const catalog=JSON.parse(await readFile(path.join(root,'guided/data/catalog.json'),'utf8'));
  async function exportText(full){
    await until(()=>run("!document.body.hasAttribute('aria-busy')"),'工作台可导出');
    await click('#open-save');
    await run("window.captured=null;window.nativeUrl??=URL.createObjectURL.bind(URL);URL.createObjectURL=b=>{b.text().then(v=>captured=v);return nativeUrl(b)}");
    await click(full?'#export-full':'#export-old');
    const text=await until(()=>run('window.captured'),'导出文件');await click('#save-dialog .close');return text;
  }
  async function importText(data){
    await click('#open-save');await run("document.querySelector('#import-text').value="+JSON.stringify(data));await click('#import-paste');
    await click('#import-preview button');await until(()=>run("!document.querySelector('#save-dialog').open"),'载入存档',120000);
    await home();
  }
  async function roundTrip(code){
    await run("localStorage.setItem('deductrium-save',"+JSON.stringify(code)+")");
    await page.goto(base+'/original/index.html',{waitUntil:'domcontentloaded',timeout:150000});
    await until(()=>run("document.querySelector('#loading')?.classList.contains('hide')&&document.getElementById('destructed-gates')?.textContent!=='0'"),'原版回载',150000);
    await run("document.querySelector('.progress-btns button').click()");
    const result=await run("document.querySelector('#progress-txtarea').value");
    await page.goto(base);await home();
    return result;
  }
  async function assertCurrentBadges(status,role){
    const selected=page.locator('#page .question-row[aria-current="true"]');
    assert.equal(await selected.count(),1,'书页上应只有一道当前题');
    for(const item of [selected,page.locator('#target')]){
      assert.equal(await item.getAttribute('data-status'),status);
      const roleBadge=item.locator('[data-badge="'+role+'"]');
      const statusBadge=item.locator('[data-badge="'+status+'"]');
      assert(await roleBadge.isVisible()&&await statusBadge.isVisible(),role+' 标记应与完成状态同时显示');
      const background=badge=>badge.evaluate(el=>getComputedStyle(el).backgroundColor);
      assert.notEqual(await background(roleBadge),await background(statusBadge),'题目性质与通过状态应有独立配色');
    }
  }
  async function assertFirstReward(issued){
    const amount='1 µg'+(issued?' · 已发放':'');
    assert.equal(await page.locator('#page .question-row.selected [data-badge=reward]').textContent(),'+'+amount);
    assert.equal(await page.locator('#target small.economy-note').filter({hasText:'证明奖励'}).textContent(),'证明奖励 · '+amount);
    if(await page.locator('#hint-sheet').isVisible()){
      await waitText('#hint-pane','本题独立奖励 '+amount);
      if(!issued)assert.doesNotMatch(await page.locator('#hint-pane').textContent(),/本题独立奖励 1 µg · 已发放/);
    }
  }
  await page.goto(base);await home();console.log('新档工作台已打开');
  assert((await page.locator('#page .lead').textContent()).includes('公理模式（axiom schema）'));
  assert.equal(await page.locator('#wallet').textContent(),'当前推理素：0 µg');
  await click('#wallet');
  assert.equal(await page.locator('#route-tabs [aria-pressed=true]').textContent(),'推理素花费');
  const macroEntrance=page.locator('#unlock-routes [data-gate="43"]');
  await macroEntrance.locator('summary').first().click();
  await macroEntrance.locator('.income-options summary').click();
  assert.match(await macroEntrance.locator('.income-options button').first().textContent(),/1 µg/);
  await page.locator('#route-chapter').selectOption('arithmetic');
  assert.equal(await page.locator('#unlock-routes [data-worked-hint="780"]').count(),1);
  assert.equal(await page.locator('#unlock-routes [data-gate="2792"]').count(),0);
  await page.locator('#route-chapter').selectOption('numbers');
  assert.equal(await page.locator('#unlock-routes [data-worked-hint="576"]').count(),1);
  for(const gate of [2792,2797,2811])assert.equal(await page.locator('#unlock-routes [data-gate="'+gate+'"]').count(),1);
  await page.locator('#route-chapter').selectOption('sets');
  await page.locator('#unlock-search').fill('配对公理');
  const pairing=page.locator('#unlock-routes [data-gate="468"]');
  assert.match(await pairing.textContent(),/500 µg/);
  await click('#route-tabs [data-mode="constructions"]');
  await page.locator('#route-chapter').selectOption('sets');
  await page.locator('#route-kind').selectOption('named');
  await page.locator('#unlock-search').fill('空集');
  const emptySet=page.locator('#unlock-routes [data-construction="494"]');
  assert.match(await emptySet.textContent(),/唯一/);
  assert(await emptySet.locator('button.route-link').count()>0);
  await click('#unlock-sheet .close');
  async function checkLayout(){
    const layout=await page.evaluate(()=>{
      const engine=document.querySelector('#engine');
      const doc=engine.contentDocument;
      let scrollParents=0;
      for(let node=doc.querySelector('#prop-list');node;node=node.parentElement){
        if(/auto|scroll/.test(doc.defaultView.getComputedStyle(node).overflowY)&&node.scrollHeight>node.clientHeight+2)scrollParents++;
      }
      return {right:engine.clientWidth/innerWidth,height:engine.clientHeight/innerHeight,scrollParents,
        bodyScroll:doc.documentElement.scrollHeight-doc.documentElement.clientHeight};
    });
    assert(layout.right>.60&&layout.height>.60&&layout.scrollParents<=1&&layout.bodyScroll<=1,JSON.stringify(layout));
  }
  await page.setViewportSize({width:1280,height:720});await checkLayout();
  const divider=page.getByRole('separator',{name:'教材宽度'});
  await divider.press('ArrowLeft');assert.equal(await divider.getAttribute('aria-valuenow'),'31');
  await divider.press('Home');
  await click('#open-index');await click('[data-filter="hints"]');
  assert(await run("document.querySelector('#library-dialog').getBoundingClientRect().right<=document.querySelector('#engine').getBoundingClientRect().left"));
  const frame=page.frameLocator('#engine'),input=frame.locator('#action-input');
  const recordSteps=async entries=>{
    for(const cmd of entries){await input.fill(cmd);await frame.locator('#classic-execute').click();}
  };
  const identity=A=>['d a1 '+A+' '+A+'>'+A,'d a1 '+A+' '+A,'d a2 '+A+' '+A+'>'+A+' '+A,'d mp 2 0','d mp 3 1'];
  await input.fill('a1');
  await frame.locator('#autocomplete-list li').first().waitFor();
  await input.fill('');
  await page.locator('#search').fill('');await click('[data-filter="toc"]');await click('#library-dialog .close');
  await page.setViewportSize({width:1520,height:950});
  assert(await page.locator('.exercise-group').count()>1);assert(await page.locator('#target .target-purpose').isVisible());
  if(process.env.DEDUCTRIUM_SCREENSHOT)await page.screenshot({path:process.env.DEDUCTRIUM_SCREENSHOT});
  await assertCurrentBadges('pending','key');
  await assertFirstReward(false);
  await click('#target .primary');await waitText('#target','尚未找到');
  await run("document.querySelectorAll('#target .target-actions button')[1].click();const d=document.querySelector('#hint-pane details');d.open=true;d.querySelector('details').open=true;");
  await assertFirstReward(false);
  await recordSteps(identity('a'));
  await click('#target .primary');await waitText('#target','证明已验证');
  await waitText('#wallet','1 µg');await waitText('#target','推理素 +1 µg，已到账');
  assert.match(await page.locator('#target .feedback').textContent(),/获得成就.*我推出我/);
  await click('#target .primary');await waitText('#target','证明已验证');assert.equal(await page.locator('#wallet').textContent(),'当前推理素：1 µg');
  assert.doesNotMatch(await page.locator('#target .feedback').textContent(),/已到账|获得成就/);
  await assertCurrentBadges('verified','key');
  await assertFirstReward(true);
  await waitText('.practice-head','未通过 '+(await page.locator('#page .question-row').count()-1));
  await page.getByRole('button',{name:'标记此题',exact:true}).click();
  // Use a second real task and return to the first one with its independent input draft.
  const firstQuestion=await run("document.querySelector('#page .question-row.selected').title");
  await click('#hint-sheet .close');
  await input.fill('a1 A B');
  const workedOrdinary=catalog.find(q=>q.sourceLine===38);
  await page.locator('#page [data-question-id="'+workedOrdinary.id+'"]').click();
  await until(()=>run("!document.body.hasAttribute('aria-busy')&&document.querySelector('#page .question-row.selected').title!=="+JSON.stringify(firstQuestion)),'切换题目');
  await page.locator('#target').getByRole('button',{name:'分步提示',exact:true}).click();
  const reflectionQuestion=page.locator('#hint-pane .reflection-question');
  async function assertReflection(exercise){
    await reflectionQuestion.waitFor();
    assert.equal(await reflectionQuestion.textContent(),reflectionQuestions[exercise.sourceLine]);
  }
  await assertReflection(workedOrdinary);
  const ordinaryLevel=page.locator('#hint-pane [data-hint-level="1"]');
  await ordinaryLevel.locator('summary').click();
  assert.match(await ordinaryLevel.textContent(),/购买后可读.*可逐行输入的推理示范/);
  assert.equal(await page.locator('#hint-pane .step').count(),0);
  assert.equal(await page.locator('#hint-pane').getByRole('button',{name:'填入推理栏'}).count(),0);
  await click('#hint-sheet .close');
  await input.fill('a1 B B');
  await run("Array.from(document.querySelectorAll('#page .question-row')).find(b=>b.title==="+JSON.stringify(firstQuestion)+").click()");
  await until(async()=>await input.inputValue()==='a1 A B','恢复题目草稿');
  await assertFirstReward(true);
  await page.setViewportSize({width:390,height:844});
  assert(await run('document.documentElement.scrollWidth<=innerWidth+1'),'手机横向溢出');
  await page.setViewportSize({width:1520,height:950});
  await click('#bookmark');await delay(550);await home();
  const afterProof=JSON.parse(await exportText(true));assert(afterProof.book.passed.includes('aa'));assert(afterProof.book.bookmarks.length);
  const openingRewards=afterProof.engine.current.global[0];
  assert(openingRewards.includes('type'));
  assert(!openingRewards.includes('macro')&&!openingRewards.includes('宏门'));
  const smallLegacy=await exportText(false);
  assert(afterProof.book.markedQuestions.includes('aa'));assert(afterProof.book.recentQuestions.includes('aa'));
  await page.reload();await home();await waitText('#target','已验证');
  await page.locator('#target').getByRole('button',{name:'分步提示',exact:true}).click();
  assert(await run("document.querySelector('#hint-pane details details').open"));
  await assertFirstReward(true);
  assert.equal(await page.locator('#wallet').textContent(),'当前推理素：1 µg');
  await click('#hint-sheet .close');
  await click('#open-index');await click('[data-filter="open"]');
  const macroExercise=catalog.find(q=>q.sourceLine===82);
  await page.locator('#search').fill(macroExercise.target);
  await page.locator('#index-results').locator('[data-question-id="'+macroExercise.id+'"]').click();
  await waitText('#target .primary','支付 1 µg');
  await click('#target .primary');await waitText('#wallet','当前推理素：0 µg');
  if(await page.locator('#tools-dialog').isVisible())await click('#tools-dialog .close');
  const paidMacro=JSON.parse(await exportText(true));
  assert(paidMacro.engine.current.global[0].includes('macro'));
  assert(paidMacro.engine.current.global[0].includes('宏门'));
  assert(!paidMacro.engine.current.global[0].includes('hyp'));
  assert(!paidMacro.book.passed.includes('.i'),'支付宏入口不应通过录制恒等推理的练习');
  await recordSteps(['clear',...identity('$0'),'m OpeningIdentity']);
  await click('#target .primary');await waitText('#target','证明已验证');
  const afterIdentity=JSON.parse(await exportText(true));
  assert(afterIdentity.book.passed.includes('.i')&&afterIdentity.engine.current.global[0].includes('hyp'));
  // Isolate the first encounter with the actual deduction theorem. Only the
  // fixture supplies the prerequisite and funds. The real engine charges the
  // gate and grants the rule when the learner explicitly enters.
  const metaFixture=structuredClone(afterProof);
  metaFixture.book.opened.push('logic-meta');
  metaFixture.engine.current.global[0].push('mct');
  metaFixture.engine.current.global[1]=20;
  await importText(JSON.stringify(metaFixture));
  await click('#open-index');await click('[data-filter="open"]');
  const target=catalog.find(q=>q.sourceLine===219).target;
  const indexed=page.locator('#index-results .question-row').filter({has:page.locator('.qname')});
  await page.locator('#search').fill(target);
  await indexed.evaluateAll((rows,id)=>rows.find(r=>r.dataset.questionId===id).click(),catalog.find(q=>q.sourceLine===219).id);
  await waitText('#target .primary','支付 20 µg');assert.equal(await page.locator('#wallet').textContent(),'当前推理素：20 µg');
  const openReference=()=>page.locator('#target').getByRole('button',{name:'定理与术语速查',exact:true}).click();
  const category=id=>page.locator('#tool-categories [data-category="'+id+'"]');
  const toolSearch=page.locator('#tool-search');
  const toolResults=page.locator('#tool-results');
  const referenceCard=id=>toolResults.locator('[data-card="'+id+'"]');
  const ruleSupplement=toolResults.locator('summary').filter({hasText:/^a1 \/ a2 · /});
  const selectCategory=async id=>{
    await category(id).click();
    assert.equal(await category(id).getAttribute('aria-pressed'),'true');
    assert.equal(await page.locator('#tool-categories [aria-pressed="true"]').count(),1);
  };
  await openReference();
  await selectCategory('all');
  assert(await ruleSupplement.isVisible());
  await selectCategory('assistant');
  for(const id of ['intro','rfl','eq（策略）','fnext（策略）'])assert(await referenceCard(id).isVisible());
  for(const id of ['eq','fnext','mp','dt','fiber'])assert.equal(await referenceCard(id).count(),0);
  assert.equal(await ruleSupplement.count(),0);
  await toolSearch.fill('fnext');
  assert(await referenceCard('fnext（策略）').evaluate(el=>el.open));
  await selectCategory('types');
  assert.equal(await toolSearch.inputValue(),'fnext');
  assert(await referenceCard('fnext').evaluate(el=>el.open));
  await selectCategory('rules');
  assert.equal(await toolSearch.inputValue(),'fnext');
  await waitText('#tool-results','没有找到匹配的条目');
  await toolResults.getByRole('button',{name:'在全部分类中搜索'}).click();
  assert.equal(await toolSearch.inputValue(),'fnext');
  assert(await referenceCard('fnext').evaluate(el=>el.open));
  await toolSearch.clear();
  await selectCategory('rules');
  for(const id of ['mp','a4'])assert(await referenceCard(id).isVisible());
  assert.equal(await referenceCard('intro').count(),0);
  await selectCategory('packs');
  const propPack=referenceCard('.prop');
  await propPack.locator('summary').click();
  await propPack.getByRole('button',{name:'查看包内规则与取得条件'}).click();
  await waitText('#pack-content','命题逻辑定理包');
  await click('#pack-sheet .close');
  await openReference();
  assert.equal(await category('packs').getAttribute('aria-pressed'),'true');
  await selectCategory('terms');
  assert(await referenceCard('fiber').isVisible());
  assert.equal(await referenceCard('mp').count(),0);
  assert.equal(await ruleSupplement.count(),0);
  await click('#tools-dialog .close');
  await click('#target .primary');
  await until(()=>run("!document.querySelector('#tools-dialog').hidden && !!document.querySelector('[data-card=dt]')"),'初次解锁演绎元定理');
  await waitText('#tool-results','新解锁的数学工具');
  await waitText('#tool-results .prefix-help','无需先在规则列表里创建');
  await waitText('[data-card=dt] summary','前缀 >');
  await waitText('[data-card=dt] pre','d >keepH p q');
  await waitText('#wallet','0 µg');
  await page.locator('#tool-search').fill('mdt');
  assert(await page.locator('[data-card="dt"] pre').isVisible());
  await click('#tools-dialog .close');await frame.getByRole('button',{name:'元定理用法'}).click();
  await page.locator('#tools-dialog').waitFor({state:'visible'});
  assert.equal(await category('meta').getAttribute('aria-pressed'),'true');
  await page.locator('#tool-search').fill('vce.&1');
  await waitText('[data-card=et][open] pre','d vce.&1 0');
  await waitText('[data-card=et][open] pre','Vx:(x@a>Ey:y@x)');
  await page.locator('#tool-search').fill('mdt');
  assert(await page.locator('[data-card="dt"]').isVisible());
  await selectCategory('all');
  for(const [query,id,example] of [['witness','witness','3×4=12'],['辖域','scope','P(x)'],['运输','fiber','B(y)'],['良定义','representative','奇数类'],['equivalence class','representative','奇数类'],['proof term','inhabitant','3 : nat']]){
    await page.locator('#tool-search').fill(query);
    const entry=page.locator('#tool-results details').first();
    assert.equal(await entry.getAttribute('data-card'),id);
    assert(await entry.evaluate(el=>el.open));
    assert.match(await entry.locator('summary').textContent(),/（[a-z][a-z ]+）/i);
    assert((await entry.innerText()).includes(example));
  }
  await click('#tools-dialog .close');
  // A pack entry is readable before its proof and actually added to the
  // native shelf after verifying a learner-recorded macro.
  const packFixture=structuredClone(afterIdentity);
  Object.assign(packFixture.book,{section:'logic-meta',question:'ccmp',layer:'fs',preview:true});
  packFixture.book.opened.push('logic-meta');
  await importText(JSON.stringify(packFixture));
  await page.locator('#target').getByRole('button',{name:/通过后解锁.*命题逻辑定理包/}).click();
  await waitText('#pack-content','通过后解锁');await waitText('#pack-content .route-link','在两层共同条件下做 mp');
  await click('#pack-sheet .close');await click('#target .primary');await waitText('#target .primary','验证证明');
  const steps=JSON.parse(await readFile(path.join(root,'guided/data/milestones.json'),'utf8'))[208];
  const keys=['clear','hyp $0>($1>$2)','hyp $0>($1>($2>$3))',
    ...steps.map(([name,refs,vals])=>['d',name,...refs,...vals].join(' ')),'m PackEntry'];
  await recordSteps(keys);
  await frame.locator('#rule-search').fill('PackEntry');
  assert.equal(await frame.locator('.rule-name').first().textContent({timeout:3000}),'PackEntry');
  await click('#target .primary');await waitText('#target','证明已验证');
  await waitText('#pack-content .earned-pack','命题逻辑定理包');
  assert(await page.locator('#pack-sheet').isVisible());
  const awarded=JSON.parse(await exportText(true));
  assert.equal(awarded.engine.current.global[0].filter(x=>x==='.prop').length,1);
  assert(JSON.parse(awarded.engine.current.fs).at(-2).includes('.t'));
  await click('#pack-sheet .close');
  const fixture=(await readdir(path.join(root,'saves'))).find(s=>s.endsWith('.txt'));
  await importText(await readFile(path.join(root,'saves',fixture),'utf8'));
  const imported=JSON.parse(await exportText(true));assert.equal(imported.book.historical.length,284);
  assert.equal(await page.locator('#wallet').textContent(),'当前推理素：164,909 µg');
  await checkProgress(page,imported);
  const uniquePassed=new Set([...imported.book.passed,...imported.book.historical]);
  assert.equal(await page.locator('.metrics strong').nth(1).textContent(),String(594-uniquePassed.size));
  await page.locator('.progress-line button').first().click();
  assert(await page.locator('#library-dialog').isVisible());
  assert.equal(await page.locator('[data-filter="pending"]').getAttribute('aria-pressed'),'true');
  await page.locator('#library-dialog .close').click();
  assert.equal(JSON.parse(imported.engine.current.tt).filter(Boolean).length,211);
  assert.equal(JSON.parse(imported.engine.current.fs).at(-2).length,844);
  await click('[data-layer="fs"]');
  await checkLayout();
  const search=await run("(()=>{const d=document.querySelector('#engine').contentDocument;const x=d.getElementById('rule-search');x.value='mp';const t=performance.now();x.dispatchEvent(new Event('input'));return [Math.round(performance.now()-t),d.querySelectorAll('.rule-row').length]})()");
  assert(search[1]>0&&search[1]<100);assert(search[0]<200,'真实定理库首次搜索延迟过高');
  const old=await exportText(false);
  const reexport=await roundTrip(old);assert(reexport.length>10000);
  await importText(reexport);
  const restored=JSON.parse(await exportText(true));assert.equal(restored.book.historical.length,284);
  await click('[data-layer="fs"]');
  await checkRuleManager(page,afterProof,restored,importText,exportText,roundTrip);
  // Full backup independently carries the earlier book, proof, hints and bookmark.
  await importText(JSON.stringify(afterProof));assert((await exportText(true)).includes('"aa"'));
  const numberCodec=new LegacyCodec('survival');
  const numberFixture=numberCodec.deserializeStr(smallLegacy).split('-(=)-');
  const numberGlobal=JSON.parse(numberFixture[0]);
  const numberRewards=JSON.parse(await readFile(path.join(root,'guided/data/rewards.json'),'utf8'));
  const embedding=numberRewards.find(reward=>reward.id==='dQ2R');
  numberGlobal[0].push('Z299','dZ+','dZop','dR',embedding.hash,'dCauchy2R','dQ/','Cauchy2R@R');
  numberFixture[0]=JSON.stringify(numberGlobal);
  await importText(numberCodec.serializeStr(numberFixture.join('-(=)-')));
  const recovered=JSON.parse(await exportText(true));
  const restoredRules=JSON.parse(recovered.engine.current.fs).at(-2);
  for(const name of ['dZ-','.Pr1','.Pr2','ddkCut','dR','dR<=','dQ2R','dRising','dCauchy2R','dQ/'])assert.equal(restoredRules.filter(rule=>rule===name).length,1,name);
  const packed=recovered.engine.current.hsTable.reconciledPacks;
  for(const id of ['dZ+','dZop','dR','dCauchy2R'])assert(packed.includes(id),id);
  await importText(JSON.stringify(recovered));
  const again=JSON.parse(await exportText(true));
  assert.deepEqual(JSON.parse(again.engine.current.fs).at(-2),restoredRules);
  assert.equal(again.engine.current.global[1],recovered.engine.current.global[1]);
  assert(recovered.book.historical.includes(catalog.find(question=>question.sourceLine===763).id));
  assert(!recovered.book.passed.includes(catalog.find(question=>question.sourceLine===763).id));
  for(const title of ['乘乘除除(Q)','完完备备(R)'])assert(recovered.engine.current.global[0].includes('[ach]'+title));
  {
    // Reconstruct the three replacements from genuine gate keys and lifetime
    // income. A compatibility export must not masquerade as map exploration.
    const courseFlags=['构造自然数集 ω','ω 与 ω∪{ω} 等势','临界质量（累计获得 450 g 推理素）'];
    const oldFlags=['ω^ω','ω^ω^ω^ω','临界质量（累计获50.1kg推理素）'];
    const achievementFixture=numberCodec.deserializeStr(smallLegacy).split('-(=)-');
    const globalState=JSON.parse(achievementFixture[0]);
    globalState[0].push(...[1711,649].map(line=>catalog.find(q=>q.sourceLine===line).hash));
    globalState[1]=449e6;globalState[2]=1e6;
    achievementFixture[0]=JSON.stringify(globalState);
    await importText(numberCodec.serializeStr(achievementFixture.join('-(=)-')));
    await page.locator('#progress').getByRole('button',{name:'成就',exact:true}).click();
    for(const name of courseFlags)assert.equal(await page.locator('#achievement-progress .achievement-cell[data-state="earned"]').filter({hasText:name}).count(),1);
    await page.locator('#progress').getByRole('button',{name:'章节进度',exact:true}).click();
    const compatible=await exportText(false);
    const returned=JSON.parse(numberCodec.deserializeStr(compatible).split('-(=)-')[0]);
    for(const name of [...courseFlags,...oldFlags])assert(!returned[0].includes('[ach]'+name));
    assert.deepEqual(returned.slice(1,3),globalState.slice(1,3));
    await importText(compatible);
    const throughLegacy=JSON.parse(await exportText(true)).engine.current.global[0];
    for(const name of courseFlags)assert(throughLegacy.includes('[ach]'+name));
  }
  const longQuestion=catalog.find(q=>q.sourceLine===1044);
  const definitionFixture=structuredClone(afterProof);
  Object.assign(definitionFixture.book,{section:'tt-nat',question:longQuestion.id,layer:'tt',preview:true});
  definitionFixture.book.opened.push('tt-nat');
  await importText(JSON.stringify(definitionFixture));
  await page.getByRole('button',{name:'读完整题面'}).click();
  assert.equal(await page.locator('#full-statement pre').textContent(),questionStatement(longQuestion));
  assert(await page.locator('#hint-sheet').isHidden());

  // Looking up the source, entering the construction and purchasing a hint
  // must all leave the named multiplication unavailable.
  const multiplication=catalog.find(q=>q.sourceLine===1242);
  const integerFixture=structuredClone(afterProof);
  Object.assign(integerFixture.book,{section:'tt-int',question:multiplication.id,layer:'tt',preview:true});
  integerFixture.book.opened.push('tt-int');
  const prerequisites=requiredProofTools(multiplication);
  assert(!prerequisites.includes('ttmulZ'));
  const fixtureRewards=integerFixture.engine.current.global[0];
  fixtureRewards.push(...prerequisites.filter(id=>!fixtureRewards.includes(id)));
  integerFixture.engine.current.global[1]=hintStepsFor(multiplication)[0].cost;
  await importText(JSON.stringify(integerFixture));
  await page.locator('#target').getByRole('button',{name:'定理与术语速查'}).click();
  await click('#see-unlocks');await page.locator('#unlock-search').fill('ttmulZ');
  const how=page.locator('#unlock-routes .unlock-route');
  assert.equal(await how.count(),1);
  await how.locator('summary').click();
  assert.match(await how.locator('summary').textContent(),/凭证明解锁/);
  const source=how.locator('button.route-link');
  assert.equal(await source.count(),1);
  await source.click();await waitText('#target .primary','验证证明');
  await page.locator('#target').getByRole('button',{name:'分步提示'}).click();
  await page.locator('#hint-pane [data-hint-level="1"] summary').click();
  const firstHint=page.locator('#hint-pane [data-hint-level="1"]').getByRole('button',{name:/支付/});
  await firstHint.click();
  await waitText('#wallet','当前推理素：0 µg');
  const hintSave=JSON.parse(await exportText(true));
  assert(hintSave.engine.current.global[0].includes('[set]learning-hint:'+multiplication.id+':1'));
  assert(!hintSave.engine.current.global[0].includes('ttmulZ'));
  assert(!hintSave.book.passed.includes(multiplication.id));

  // Reach a book-only walkthrough through the fee index, then revisit it after
  // sending the actual save through the original frontend.
  const lesson=workedHints.find(h=>h.line===857),exercise=catalog.find(q=>q.sourceLine===lesson.line);
  const budget=structuredClone(afterProof);
  budget.book.opened.push(typeLesson(exercise).section);
  // The original export carries unlocked tools and uses them to recover chapter access.
  budget.engine.current.global[0].push('ttsimplFn','ttnotFn');
  const lessonCost=hintStepsFor(exercise)[0].cost;
  budget.engine.current.global[1]=lessonCost;
  budget.engine.current.tt=JSON.stringify(['true : True']);
  budget.engine.current.ttFolders={folders:[{id:'f1',name:'例子',parent:''}],rows:['f1']};
  const emptyBudget=structuredClone(budget);
  emptyBudget.engine.current.global[1]=0;
  await importText(JSON.stringify(emptyBudget));
  const beforeReflection=JSON.parse(await exportText(true)).engine.current.global;
  await click('#open-index');await click('[data-filter="hints"]');
  await page.locator('#search').fill(reflectionQuestions[exercise.sourceLine]);
  const reflectionResult=page.locator('#index-results [data-question-id="'+exercise.id+'"]');
  const indexQuestion=reflectionResult.locator('.index-question');
  await indexQuestion.waitFor();
  assert((await indexQuestion.textContent()).includes(reflectionQuestions[exercise.sourceLine]));
  await indexQuestion.click();
  await page.locator('#page .question-row.selected[data-question-id="'+exercise.id+'"]').waitFor();
  await assertReflection(exercise);
  await waitText('#wallet','当前推理素：0 µg');
  await click('#hint-sheet .close');
  const afterReflection=JSON.parse(await exportText(true)).engine.current.global;
  assert.deepEqual(afterReflection.slice(1,3),beforeReflection.slice(1,3));
  const receipts=global=>global[0].filter(flag=>/^\[set\]learning-(hint|part):/.test(flag));
  assert.deepEqual(receipts(afterReflection),receipts(beforeReflection));
  await importText(JSON.stringify(budget));
  const lessonLabel=lesson.preview||lesson.title;
  await click('#open-index');await click('[data-filter="hints"]');
  await page.locator('#search').fill(exercise.target);
  const listed=page.locator('#index-results [data-question-id="'+exercise.id+'"] .index-steps');
  const localStep=typeLesson(exercise).steps[0];
  assert((await listed.textContent()).includes(lessonLabel));
  assert(!(await listed.textContent()).includes(localStep.title));
  await page.locator('#search').fill(localStep.hint);
  assert.equal(await listed.count(),0,'未购买的推导提示不能成为目录搜索结果');
  await click('#library-dialog .close');
  await click('#wallet');await page.locator('#unlock-search').fill(lessonLabel);
  const entry=page.locator('#unlock-routes [data-worked-hint="'+lesson.line+'"]');
  await entry.locator('summary').click();await entry.locator('button').click();
  const detail=page.locator('#hint-pane [data-hint-level="1"]');
  await detail.locator('summary').click();
  assert.equal(await detail.getByText(lesson.paragraphs[0],{exact:true}).count(),0);
  assert.equal(await page.locator('#hint-pane .step, #hint-pane table').count(),0);
  await detail.getByRole('button',{name:/支付/}).click();
  await waitText('#wallet','当前推理素：0 µg');
  assert(await detail.getByText(lesson.paragraphs[0],{exact:true}).isVisible());
  assert(await page.locator('#hint-pane .step').count()>0);
  const bought=JSON.parse(await exportText(true));
  assert(!bought.book.passed.includes(exercise.id));
  assert.equal(bought.engine.current.global[3],budget.engine.current.global[3]);
  const restoredBook=await roundTrip(await exportText(false));
  const globalAfter=JSON.parse(new LegacyCodec('survival').deserializeStr(restoredBook).split('-(=)-')[0]);
  assert(globalAfter[0].includes('[set]learning-hint:'+exercise.id+':1'));
  assert(globalAfter[0].some(flag=>flag.startsWith('[set]learning-tt-folders:')));
  assert.deepEqual(globalAfter.slice(1,4),[0,budget.engine.current.global[2]+lessonCost,budget.engine.current.global[3]]);
  await importText(restoredBook);
  const returnedTypes=JSON.parse(await exportText(true)).engine.current;
  assert.deepEqual(returnedTypes.ttFolders,budget.engine.current.ttFolders);
  await page.getByRole('button',{name:'类型层',exact:true}).click();
  const importedType=page.frameLocator('#engine');
  const importedProofs=importedType.locator('#inhabit-list .wrapper:visible');
  assert.equal(await importedProofs.count(),0);
  await importedType.locator('#type-folder-select').selectOption({label:'例子'});
  assert.deepEqual(await importedProofs.locator('.type-source').evaluateAll(inputs=>inputs.map(input=>input.value)),['true : True']);
  await importedProofs.locator('.tt-row-feedback.ok').waitFor();
  await click('#wallet');await page.locator('#unlock-search').fill(lessonLabel);
  assert.match(await entry.locator('summary').textContent(),/已开放/);
  await entry.locator('summary').click();await entry.locator('button').click();
  await detail.locator('summary').click();
  assert(await detail.getByText(lesson.paragraphs[0],{exact:true}).isVisible());
  assert.equal(await detail.getByRole('button',{name:/支付/}).count(),0);
  await click('#hint-sheet .close');

  // A pre-split bookmark keeps its section key, even when the chapter changes.
  const moved=structuredClone(afterProof);
  Object.assign(moved.book,{section:'sets-int',question:catalog.find(q=>q.sourceLine===575).id,layer:'fs',preview:true});
  moved.book.opened.push('sets-int');
  moved.book.bookmarks.push('sets-int');
  await importText(JSON.stringify(moved));
  assert.equal(await page.locator('#crumb').textContent(),'第五章 · 从整数到实数');
  assert.match(await page.locator('#page .folio').textContent(),/第五章\s*\/\s*第 1 节/);
  assert.equal(await page.locator('#bookmark').getAttribute('aria-pressed'),'true');
  assert.match(await page.locator('#page').textContent(),/本章导读/);
  await click('#open-index');await click('[data-filter="toc"]');
  const branches=page.locator('#index-results > .tree-branch');
  assert.equal(await branches.count(),10);
  const sectionTitles=i=>branches.nth(i).locator(':scope > .tree-branch > summary .branch-title').allTextContents();
  assert.equal((await sectionTitles(4)).at(-1),'实验：归纳中的变量捕获');
  assert.deepEqual(await sectionTitles(5),['用自然数对构造整数','计算带符号的乘法','分数和有理数','把实数写成分割','上界与柯西数列']);
  await click('#library-dialog .close');
  // A long proof in ordinary arithmetic keeps its ordinary status before purchase.
  const prime=catalog.find(q=>q.sourceLine===780);
  const primeHints=hintStepsFor(prime);
  const ordinary=structuredClone(afterProof);
  Object.assign(ordinary.book,{section:'arith-prime',question:prime.id,layer:'fs',preview:true});
  ordinary.book.opened.push('arith-prime');
  ordinary.engine.current.global[1]=primeHints[0].cost;
  await importText(JSON.stringify(ordinary));
  assert.equal(await page.locator('#target [data-badge="challenge"]').count(),0);
  assert.equal(await page.locator('#page .question-row.selected [data-badge="challenge"]').count(),0);
  assert.equal(await page.locator('#page .question-row.selected [data-badge=reward]').textContent(),'选做 +999 mg');
  await page.locator('#target').getByRole('button',{name:'分步提示'}).click();
  assert.equal(await page.locator('#hint-pane .step, #hint-pane table').count(),0);
  await assertReflection(prime);
  await click('#hint-sheet .close');
  const leakedProof=/公倍数|素因子|强归纳|归纳假设|较小的[因约]数|m\s*\+\s*1/;
  await click('#open-index');await click('[data-filter="hints"]');
  await page.locator('#search').fill(reflectionQuestions[prime.sourceLine]);
  const primeIndex=page.locator('#index-results [data-question-id="'+prime.id+'"]');
  assert(await primeIndex.locator('.index-question').isVisible());
  assert.doesNotMatch(await primeIndex.textContent(),leakedProof);
  await click('#library-dialog .close');
  await page.locator('#target').getByRole('button',{name:'分步提示'}).click();
  const primeLevels=page.locator('#hint-pane [data-hint-level]');
  assert.equal(await primeLevels.count(),primeHints.length);
  for(const hint of primeHints){
    assert.equal(await page.locator('#hint-pane').getByText(hint.paragraphs[0],{exact:true}).count(),0);
  }
  const firstPrime=primeLevels.first();
  for(const level of await primeLevels.all()){
    if(!await level.evaluate(node=>node.open))await level.locator('summary').click();
  }
  assert.doesNotMatch(await page.locator('#hint-pane').textContent(),leakedProof);
  await waitText('#hint-pane .economy-note','本题独立奖励 999 mg');
  assert.equal(await page.locator('#page .reading, #hint-pane .reading').filter({hasText:'最小因子'}).count(),0);
  const primeCostNote=page.locator('#hint-pane .economy-note').filter({hasText:'未开放的提示共'});
  const primeCostBefore=(await primeCostNote.textContent()).split(' · ')[0];
  await firstPrime.getByRole('button',{name:/支付/}).click();
  await waitText('#wallet','当前推理素：0 µg');
  assert.notEqual((await primeCostNote.textContent()).split(' · ')[0],primeCostBefore);
  async function assertFirstPrimeOnly(){
    assert.match(await firstPrime.locator('summary').textContent(),/已开放/);
    assert(await firstPrime.getByText(primeHints[0].paragraphs[0],{exact:true}).isVisible());
    for(const [index,hint] of primeHints.entries()){
      if(index===0)continue;
      assert.doesNotMatch(await primeLevels.nth(index).locator(':scope > summary').textContent(),/已开放/);
      assert.equal(await primeLevels.nth(index).getByText(hint.paragraphs[0],{exact:true}).count(),0);
    }
    assert.equal(await page.locator('#hint-pane .step, #hint-pane table').count(),0);
    assert.equal(await page.locator('#hint-pane .reading').count(),0);
  }
  // Reload as soon as the changed balance is displayed.
  await page.reload();await home();
  if(await page.locator('#hint-sheet').isHidden()){
    await page.locator('#target').getByRole('button',{name:'分步提示',exact:true}).click();
  }
  if(!await firstPrime.evaluate(level=>level.open))await firstPrime.locator('summary').click();
  await assertFirstPrimeOnly();
  await click('#hint-sheet .close');
  // An imported group receipt keeps the group amount without claiming an individual reward.
  const group=nativeRewardGroups.find(g=>g.sourceLine===695);
  const groupExercise=catalog.find(q=>q.sourceLine===689);
  const groupFixture=structuredClone(afterProof);
  Object.assign(groupFixture.book,{section:'logic-rewrite',question:groupExercise.id,layer:'fs',preview:true});
  groupFixture.book.opened.push('logic-rewrite');
  groupFixture.engine.current.global[0].push(group.id);
  await importText(JSON.stringify(groupFixture));
  const groupLabel='合证奖励 · 1 mg · 已发放';
  const groupBadges=page.locator('#page .question-row.selected [data-badge=reward]');
  assert(await groupBadges.filter({hasText:groupLabel}).isVisible());
  assert.match(await groupBadges.filter({hasText:'29 µg'}).textContent(),/\+29 µg$/);
  assert.equal(await page.locator('#target .income-options summary').first().textContent(),groupLabel);
  assert.equal(await page.locator('#wallet').textContent(),'当前推理素：1 µg');
  // A countermodel exercise keeps its explanation even for an imported pass.
  const challenge=catalog.find(q=>q.sourceLine===353);
  const challengeFixture=structuredClone(afterProof);
  Object.assign(challengeFixture.book,{section:'first-sub',question:challenge.id,layer:'fs',preview:true});
  challengeFixture.book.opened.push('first-sub');
  await importText(JSON.stringify(challengeFixture));
  await assertCurrentBadges('pending','challenge');
  await page.getByRole('button',{name:'探索题说明'}).click();
  assert.equal(await page.locator('#challenge-content details').evaluate(d=>d.open),false);
  await page.locator('#challenge-content summary').click();
  assert.match(await page.locator('#challenge-content details strong').textContent(),/反模[型]|反例/);
  await click('#challenge-sheet .close');
  const codec=new LegacyCodec('survival');
  const parts=codec.deserializeStr(smallLegacy).split('-(=)-');
  const globalState=JSON.parse(parts[0]);
  globalState[0].push(challenge.id);
  parts[0]=JSON.stringify(globalState);
  await importText(codec.serializeStr(parts.join('-(=)-')));
  await click('#open-index');await click('[data-filter="open"]');await page.locator('#search').fill(challenge.target);
  const result=page.locator('#index-results').locator('[data-question-id="'+challenge.id+'"]');
  assert.equal(await result.count(),1);
  assert.equal(await result.getAttribute('data-status'),'historical');
  assert(await result.locator('[data-badge="challenge"]').isVisible());
  await result.click();
  await until(()=>run("!document.body.hasAttribute('aria-busy') && document.querySelector('#target')?.dataset.status==='historical'"),'载入已通过的探索题');
  if(await page.locator('#tools-dialog').isVisible())await click('#tools-dialog .close');
  await assertCurrentBadges('historical','challenge');
  await page.setViewportSize({width:320,height:720});
  assert(await page.locator('#wallet').isVisible());
  assert(await run("document.querySelector('#wallet').getBoundingClientRect().right<=innerWidth"),'窄屏余额应完整可见');
  await click('#open-index');await click('[data-filter="open"]');await page.locator('#search').fill(challenge.target);
  assert(await result.locator('[data-badge="challenge"]').isVisible());
  assert(await run("document.querySelector('#library-dialog').scrollWidth <= document.querySelector('#library-dialog').clientWidth + 1"),'窄屏目录中的探索标记横向溢出');
  await click('#library-dialog .close');await click('#mobile-pane');
  assert(await page.locator('#target').isVisible());
  assert(await run("document.querySelector('#target').scrollWidth <= document.querySelector('#target').clientWidth + 1"),'窄屏当前题的标记横向溢出');
  await page.setViewportSize({width:1280,height:760});await importText(JSON.stringify(afterProof));
  const desk=page.frameLocator('#engine');
  assert.equal(await desk.locator('#hs-frame,#hs-mode,#hs-import').count(),0);
  await waitText('#target .formula',catalog.find(q=>q.id===afterProof.book.question).target);
  await desk.locator('#action-input').waitFor();
  const layout=await desk.locator('#panel-1 .lanes').evaluate(table=>{
    const scroll=document.scrollingElement;
    return {docOverflow:scroll.scrollHeight-scroll.clientHeight,
      proofWidth:table.querySelector('.proof-lane').getBoundingClientRect().width,
      width:table.clientWidth,proofHeight:table.querySelector('.proof-lane').getBoundingClientRect().height};
  });
  assert(layout.docOverflow<=1&&layout.proofWidth>layout.width*.60&&layout.proofHeight>170,JSON.stringify(layout));

  await checkBookScroll(browser,base);
  assert.deepEqual(errors,[]);
  console.log('浏览器通过：分栏、目录、状态配色、题组与未通过计数、首次解锁与查用元定理、完整题面、草稿恢复、原题验证、原版前端往返。规则搜索 '+search[0]+' ms，渲染 '+search[1]+' 行。');
}finally{
  await browser?.close();server.closeAllConnections();server.close();
}
