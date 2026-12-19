import {sections as fsSections,lessonFor as fsLesson} from '../content/logic/fs.mjs';
import {sections as ttSections,lessonFor as ttLesson} from '../content/types/tt.mjs';
import {chapters,chapterIntros,kindLabel,newBook,buildLibrary} from '../course/library.mjs';
import {loadBook,storeBook,saveOnExit} from './storage.mjs';
import {figure} from './figures.mjs';
import {notation} from './notation.mjs';
import {mathReference,terminology} from '../content/reference/math-reference.mjs';
import {extraReference} from '../content/reference/reference-extra.mjs';
import {strategyReference} from '../content/reference/strategy-reference.mjs';
import {fsReference} from '../content/reference/reference-fs.mjs';
import {courseReadings,readingDetails} from '../course/readings.mjs';
import {metatheorems,prefixHelp} from '../content/logic/metatheorems.mjs';
import {groupSpecs,purposes} from '../content/curriculum.mjs';
import {reflectionQuestions} from '../content/questions/reflection-questions.mjs';
import {explorationFor} from '../content/explorations.mjs';
import {theoremPacks,packById,packsFor,packTerms} from '../course/pack-access.mjs';
import {mass} from './mass.mjs';
import {classicLemmaReading,sharedRuleLabel} from '../solutions/classic-lemma-readings.mjs';
import {achievementRows,unlistedAchievements} from '../course/achievements.mjs';
import {feeKind,tolls,tollsFor,rewardFor,hintStepsFor,compareFunding} from '../course/economy.mjs';
import {nativeRewardGroups} from '../data/economy-map.mjs';
import {courseRequirements,hasProofTool,proofUnlocks,requiredProofTools,visibleTools} from '../course/proof-unlocks.mjs';
import {mulZAssistance,mulZMilestones} from '../content/types/mulz-assistance.mjs';
import {constructions,constructionKinds,constructionsByLine,namesAfterProof,sourceLines} from '../content/constructions.mjs';
import {questionStatement} from '../content/statements/statements.mjs';

const $=id=>document.getElementById(id), sections=[...fsSections,...ttSections];
const proofTarget=q=>q&&(q.kind==='p'||q.kind==='d')?q.target:'';
let library, requiredSources, book=newBook(), workState=null, timer, toastTimer, currentFilter='toc', searchLimit=40;
let engineStatus={tools:[]},examples,examplesRequest,recentTools=[];
const byLine=new Map(),rewardNames=new Map(),usesByTool=new Map();
let routeScope=null,routeMode='all';
let onlyMissing=false,pendingKind='all',indexScope=null,activeSheet=null,sheetOpener=null,referenceIds=[];
let referenceCategory='all';
const chapterFolders=new Set(),sectionFolders=new Set();
let ready=false, active=false, working=false, engineDirty=false, changes=0, saveQueue=Promise.resolve(), feedback='', staged=null;
const pending=new Map();let sequence=0;
function make(tag,content,cls){const el=document.createElement(tag);if(content!=null)el.textContent=content;if(cls)el.className=cls;return el}
function button(text,action,cls){const el=make('button',text,cls);el.onclick=action;return el}
function append(el,...children){el.append(...children.filter(Boolean));return el}
function clear(id){const el=$(id);el.replaceChildren();return el}
function toast(msg){$('toast').textContent=msg;$('toast').hidden=false;clearTimeout(toastTimer);toastTimer=setTimeout(()=>$('toast').hidden=true,4300)}
function showDialog(id){if(!$(id).open)$(id).showModal()}
const smallScreen=matchMedia('(max-width:740px)');
function mobilePane(desk){
  document.body.classList.toggle('mobile-desk',desk);
  $('mobile-pane').textContent=desk?'教材':'证明台';
}
function focusDesk(value){
  document.body.classList.toggle('focus-desk',value);
  $('focus-desk').setAttribute('aria-pressed',String(value));
  $('focus-desk').textContent=value?'显示书页':'收起书页';
}
function showSheet(id){
  const hintChanged=(activeSheet==='hint-sheet')!==(id==='hint-sheet');
  if(!activeSheet)sheetOpener=document.activeElement;
  for(const sheet of document.querySelectorAll('.side-sheet'))sheet.hidden=sheet.id!==id;
  activeSheet=id;$('book').inert=!!id;
  if(hintChanged&&current()){
    hintsState(current()).open=id==='hint-sheet';
    renderTarget();queueSave();
  }
  $('open-index').setAttribute('aria-expanded',String(id==='library-dialog'));
  if(id){
    focusDesk(false);mobilePane(false);
    $(id).scrollTop=0;
    ($(id).querySelector('input[type=search]')||$(id).querySelector('.close')).focus({preventScroll:true});
  }
}
function closeSheet(restoreFocus=true){
  showSheet(null);
  if(restoreFocus&&sheetOpener?.isConnected)sheetOpener.focus({preventScroll:true});
  sheetOpener=null;
}
function counts(questions){
  const pending=questions.filter(q=>!hasPassed(q)).length;
  return {pending,total:questions.length};
}
function progressTally({pending,total}){
  const done=total-pending;
  const tally=make('small',null,'progress-tally');
  tally.dataset.stage=pending===0?'complete':done?'partial':'empty';
  tally.title='已通过 '+done+' / '+total+' 题';
  const ring=make('span',null,'tally-ring');
  ring.setAttribute('aria-hidden','true');
  ring.style.setProperty('--complete',((total?done/total:0)*100)+'%');
  return append(tally,ring,make('span',total+' 题 · 未通过 '+pending));
}
function pendingButton(pending,action){
  const b=button('未通过 '+pending,action,'pending-count');
  b.dataset.stage=pending?'remaining':'complete';
  return b;
}
function applyReaderWidth(value){
  const width=Math.min(46,Math.max(22,Math.round(value)));
  if(value==null)document.documentElement.style.removeProperty('--reader-width');
  else document.documentElement.style.setProperty('--reader-width','max(250px,'+width+'%)');
  book.readerWidth=value==null?null:width;
  $('splitter').setAttribute('aria-valuenow',String(book.readerWidth??33));
}
function unitsFor(section){
  const rows=library.bySection.get(section.id),byLine=new Map(rows.map(q=>[q.sourceLine,q]));
  return groupSpecs[section.id].map((g,i)=>({
    ...g,id:'group-'+section.id+'-'+i,questions:g.lines.map(line=>byLine.get(line))
  }));
}
function rpc(action,payload={}){
  if(!ready)return Promise.reject(Error('证明工作台尚未就绪'));
  const requestId=++sequence;
  return new Promise((resolve,reject)=>{
    const timeout=setTimeout(()=>{pending.delete(requestId);reject(Error('工作台仍在计算。可保留当前输入并重试。'))},180000);
    pending.set(requestId,{resolve,reject,timeout});
    $('engine').contentWindow.postMessage({source:'guided-book',action,requestId,...payload},location.origin);
  });
}
let engineReady; const waitReady=new Promise(r=>engineReady=r);
// A rename and its possible command-line rollback are synchronous. Only lend
// the stored proof records in this workspace, never notes or other labs.
$('engine').addEventListener('guided-proof-drafts',({detail:{zone,proofs}})=>{
  if(!active)return;
  for(const draft of Object.values(book.drafts)){
    if(!draft||draft.zone!==zone)continue;
    if(Array.isArray(draft.proof?.rows))proofs.push(draft.proof);
    else if(Array.isArray(draft.props))proofs.push({rows:draft.props});
  }
});
window.addEventListener('message',e=>{
  if(e.origin!==location.origin||e.source!==$('engine').contentWindow||e.data?.source!=='guided-engine')return;
  const m=e.data;
  if(m.action==='ready'){ready=true;engineReady();return}
  if(m.action==='changed'){if(active){engineDirty=true;queueSave()}return}
  if(m.action==='reference'){openTools(m.id||'',[],'meta');return}
  if(m.action==='unlocked'&&active){
    rpc('status').then(status=>introduce(m.newTools,status)).catch(e=>toast(e.message));
    return;
  }
  const entry=pending.get(m.requestId);
  if(m.action==='result'&&entry){clearTimeout(entry.timeout);pending.delete(m.requestId);if(m.ok)entry.resolve(m.value);else entry.reject(Error(m.error||'工作台操作失败'))}
});
function queueSave(immediate=false){
  if(!active)return;
  changes++;$('sync').textContent='正在保存…';clearTimeout(timer);
  if(immediate===true)return save();
  timer=setTimeout(save,350);
}
const backup=engine=>({format:'deductrium-guided',version:1,book,engine});
function save(){
  clearTimeout(timer);
  saveQueue=saveQueue.catch(()=>{}).then(async()=>{
    if(!active)return;
    const rev=changes;
    if(engineDirty){
      engineDirty=false;
      try{workState=await rpc('snapshot')}catch(e){engineDirty=true;throw e}
    }
    await storeBook(backup(workState));
    if(rev===changes)$('sync').textContent='已保存到本机';
    return true;
  }).catch(e=>{$('sync').textContent='本地保存失败';toast('保存失败：'+e.message);return false});
  return saveQueue;
}
document.addEventListener('visibilitychange',()=>{if(document.hidden&&active)save()});
window.addEventListener('pagehide',event=>{
  if(!active||event.persisted||working)return;
  const detail={};
  $('engine').contentWindow.dispatchEvent(new CustomEvent('guided-exit-snapshot',{detail}));
  if(detail.state)saveOnExit(backup(detail.state));
});
const sec=()=>library.sectionMap.get(book.section), current=()=>library.byId.get(book.question);
const isOpen=s=>library.isOpen(s,book);
const statusLabels={verified:'已验证',historical:'已通过（存档）',pending:'未通过'};
function proofStatus(q){
  if(book.passed.includes(q.id))return 'verified';
  return book.historical.includes(q.id)?'historical':'pending';
}
const hasPassed=q=>proofStatus(q)!=='pending';
function qTitle(q){return q.title||q.name||proofTarget(q)||q.target}
function notePosition(){if(sec())book.positions[book.section]=$('book').scrollTop}
function blocked(section){
  const seen=new Set(), chain=[];
  function visit(s){
    if(!s||isOpen(s)||seen.has(s.id))return;
    seen.add(s.id);
    for(const id of library.prerequisites.get(s.id)||[]){
      const q=library.byId.get(id);if(!q||hasPassed(q))continue;
      visit(library.sectionMap.get(q.section));if(!chain.includes(q))chain.push(q);
    }
  }
  visit(section);
  openIndex();
  const root=clear('index-results');
  append(root,make('h3',section.title,'section-title'),make('p','完成以下关键练习即可进入本节。顺序从当前可做的一题开始。'));
  for(const q of chain)root.append(questionRow(q,()=>chooseFromIndex(q)));
  root.append(button('返回目录',()=>openIndex('toc'),'anchor-btn'));
}
function readSection(id,remember=true){
  const s=library.sectionMap.get(id);if(!s)return;
  if(!isOpen(s)){blocked(s);return}
  if(remember)notePosition();
  if(activeSheet)closeSheet(false);
  book.section=id;renderPage();$('book').scrollTop=book.positions[id]||0;queueSave();
}
async function busy(task){
  if(working){toast('请等当前工作台操作完成。');return}
  working=true;document.body.setAttribute('aria-busy','true');
  try{return await task()}catch(e){feedback=e.message;renderTarget();toast(e.message)}
  finally{working=false;document.body.removeAttribute('aria-busy')}
}
function clearGuideLink(){
  if(/^#q-\d+$/.test(location.hash))history.replaceState(history.state,'',location.pathname+location.search);
}
async function resumeQuestionDraft(draft,protect){
  const result=await rpc('resumeDraft',{draft,protect});
  if(result?.id&&draft.proof)Object.assign(draft.proof,{id:result.id,name:result.name});
  delete draft.restoreFailed;
  return result?.separate?'已在新表恢复本题草稿，原表的修改已保留。':'已恢复本题的证明草稿。';
}
async function selectQuestion(id,follow=false,forceLayer=true,pay=false){
  const q=library.byId.get(id);if(!q)return;
  const s=library.sectionMap.get(q.section);if(!isOpen(s)){blocked(s);return}
  return busy(async()=>{
    const changedQuestion=book.question!==id;
    const previous=engineStatus;
    if(changedQuestion&&['hint-sheet','statement-sheet','challenge-sheet'].includes(activeSheet))showSheet(null);
    const wasPreview=book.preview;
    // Do not overwrite a draft that could not be replayed with the unrelated
    // proof that was still on screen. An explicit save may replace it.
    let outgoing;
    if(changedQuestion&&current()&&!wasPreview&&!book.drafts[book.question]?.restoreFailed){
      outgoing=await rpc('draft');
      book.drafts[book.question]=outgoing;
    }
    const toll=tollsFor(q).find(tollDue);
    let receipt='';
    let boughtTools=[];
    if(pay&&tollDue(toll)){
      const balance=engineStatus.amount;
      engineStatus=await rpc('purchase',{gateId:toll.id});
      boughtTools=engineStatus.newTools||[];
      engineDirty=true;
      if(!await queueSave(true))throw Error('入口已在工作台开放，本地保存失败。请在关闭前导出存档。');
      if(balance>engineStatus.amount)receipt='已支付 '+mass(balance-engineStatus.amount)+'，已开通「'+toll.title+'」。';
    }
    const preview=tollsFor(q).some(tollDue)||requiredProofTools(q).some(id=>!canUseTool(id));
    const result=await rpc('select',{id,preview});
    if(location.hash!=='#q-'+q.sourceLine)clearGuideLink();
    book.preview=preview;
    book.question=id;if(forceLayer)book.layer=(q.kind==='t'||q.kind==='t:=')?'tt':'fs';
    if(!preview)book.recentQuestions=[id,...book.recentQuestions.filter(other=>other!==id)].slice(0,24);
    feedback=receipt+achievementNotice(previous,result);
    if(!preview&&(changedQuestion||wasPreview)&&book.drafts[id]){
      try{
        const draft=book.drafts[id];
        // An edit on the other workbench, or during a preview, need not
        // have a corresponding copy in the question we just left.
        const protectedDraft=outgoing?.zone!==draft.zone ||
          (draft.proof ? outgoing?.proof?.id!==draft.proof.id : !outgoing||!!outgoing.proof);
        feedback+=await resumeQuestionDraft(draft,protectedDraft);
      }
      catch(e){book.drafts[id].restoreFailed=true;feedback+='草稿已保留。工作台提示 '+e.message}
    }
    if(follow&&sec()?.id!==s.id)readSection(s.id);else renderPage(true);
    await presentLayer(book.layer);
    mobilePane(true);
    introduce([...boughtTools,...(result?.newTools||[])],result);
    renderTarget();engineDirty=true;queueSave();
  });
}
function badge(type,label,icon){
  const chip=make('span',null,'question-badge');
  chip.dataset.badge=type;
  if(icon){
    const mark=make('span',icon,'badge-icon');
    mark.setAttribute('aria-hidden','true');chip.append(mark);
  }
  chip.append(label);
  return chip;
}
function questionBadges(q,host){
  const status=proofStatus(q),tags=make('span',null,'question-badges');
  host.dataset.status=status;
  if(isKeyQuestion(q))tags.append(badge('key','关键题','◆'));
  else if(earnedHere(q).length)tags.append(badge('unlock','解锁题'));
  if(q.challenge){
    const tag=badge('challenge','探索题','✧');
    const meaning='查看本题要探究的问题，以及判断它能否成立的依据。';
    if(host.id==='target'){
      const link=button('',()=>openChallenge(q),'challenge-link');
      link.title=meaning;link.setAttribute('aria-label','探索题说明');append(tags,append(link,tag));
    }else{tag.title=meaning;tags.append(tag)}
  }
  if(!isOpen(library.sectionMap.get(q.section)))tags.append(badge('locked','待解锁'));
  tags.append(badge(status,statusLabels[status],status==='pending'?'○':'✓'));
  return tags;
}
function questionRow(q,action){
  const selected=book.question===q.id;
  const row=button('',action,'question-row'+(selected?' selected':''));
  if(selected)row.setAttribute('aria-current','true');
  const title=append(make('span',null,'question-heading'),make('span',proofTarget(q).includes('⊢')?'规则':kindLabel[q.kind],'kind-chip'),make('span',qTitle(q),'qname'));
  const tags=questionBadges(q,row),reward=proofRewardLabel(q);
  if(reward){
    const amount=badge('reward',(isKeyQuestion(q)?'+':'选做 +')+reward);
    amount.title='证明奖励 · '+reward;tags.append(amount);
  }
  for(const group of nativeRewardGroups){
    if(group.lines.includes(q.sourceLine))tags.append(badge('reward',groupRewardLabel(group)));
  }
  const display=notation(q);
  append(row,title,tags,display?make('span',display,'question-formula'):null);
  row.dataset.questionId=q.id;row.title=questionStatement(q);return row;
}
function openChallenge(q){
  const entry=explorationFor(q);if(!entry)return;
  const host=clear('challenge-content');
  append(host,make('h3',qTitle(q)),make('p','这是一道探索题。后续小节不要求通过这道题。'),
    make('pre',questionStatement(q),'example'),make('p',reflectionQuestions[q.sourceLine],'reflection-question'));
  const answer=make('details',null,'ref-card');
  append(host,append(answer,make('summary','查看本题的判断与理由'),make('strong',entry.assessment),make('p',entry.basis),make('p',entry.reason)));
  for(const line of entry.related||[]){
    const other=[...library.byId.values()].find(item=>item.sourceLine===line);
    if(other)answer.append(button(qTitle(other),()=>chooseFromIndex(other),'route-link'));
  }
  showSheet('challenge-sheet');
}
function packOwned(pack){return engineStatus.tools?.includes(pack.id)||engineStatus.mode==='creative'}
const routesByLine=new Map();
for(const route of proofUnlocks){
  for(const line of route.lines){
    if(!routesByLine.has(line))routesByLine.set(line,[]);
    routesByLine.get(line).push(route);
  }
}
function earnedHere(q){return visibleTools((routesByLine.get(q.sourceLine)||[]).flatMap(r=>r.tools))}
function isKeyQuestion(q){return library.routeKeys.has(q.id)||library.usesOfDefinition.has(q.id)||requiredSources.has(q.sourceLine)}
function unlockNotes(q,inTarget=false){
  const notes=[];
  const uses=library.usesOfDefinition.get(q.id);
  if(uses)notes.push(make('small','在类型层定义 '+q.name.slice(2)+'，后面有 '+uses.length+' 道练习会用到它。','pack-label'));
  for(const route of routesByLine.get(q.sourceLine)||[]){
    const names=visibleTools(route.tools).filter(id=>!packById.has(id));
    if(!names.length)continue;
    const joint=route.lines.length>1;
    const text=(joint?'合计完成 '+route.lines.length+' 道构造练习后解锁':'通过后解锁')+' · '+names.map(toolName).join('、');
    notes.push(joint&&inTarget?button(text+' ›',()=>openUnlocks({tool:names[0]}),'pack-name'):make('small',text,'pack-label'));
  }
  return notes;
}
function packState(pack){
  const {fee,line}=pack,q=byLine.get(line);
  if(packOwned(pack))return '已取得';
  if(fee&&!tollDue(fee))return '已开通，可领取';
  const passed=engineStatus.passed?.includes(q.id);
  if(!fee)return passed?'可领取':'通过后解锁';
  const price=mass(fee.cost);
  if(!passed)return '通过后可购买 · '+price;
  const missing=fee.cost-engineStatus.amount;
  return missing>0?'题目已通过 · 售价 '+price+' · 还差 '+mass(missing):'可购买 · '+price;
}
function packLabel(pack){return packState(pack)+' · '+pack.title}
function packRequirement(pack){
  const q=byLine.get(pack.line);
  return '通过「'+qTitle(q)+'」'+(pack.fee?'后可花 '+mass(pack.fee.cost)+' 购买':'即可取得');
}
function packPreview(pack,position){
  const q=byLine.get(pack.line),note=make('div',null,'pack-preview pack-offer');
  note.dataset.pack=pack.id;
  const heading=make('div',null,'pack-heading');
  append(heading,button(pack.title+'　›',()=>openPacks(pack.id),'pack-name'),make('strong',packState(pack),'pack-status'));
  const ref=button('解锁题 · 本组第 '+position+' 题「'+qTitle(q)+'」',()=>goToPackQuestion(q),'pack-source');
  append(note,heading,ref,make('small',pack.purpose));
  return note;
}
function goToPackQuestion(q){
  if(isOpen(library.sectionMap.get(q.section))&&hasPassed(q))onlyMissing=false;
  chooseFromIndex(q);
}
function openPacks(id,justEarned=false){
  const host=clear('pack-content');
  const packs=id?theoremPacks.filter(pack=>pack.id===id):theoremPacks;
  host.append(make('p','取得定理包后，在推理层的规则库搜索规则名，就能在证明里引用它。'));
  for(const pack of packs){
    const card=make('details',null,'ref-card pack-card');
    card.open=!!id;card.dataset.pack=pack.id;
    const q=byLine.get(pack.line),fee=pack.fee;
    const summary=make('summary',pack.title+'　'+packState(pack));
    if(!id)summary.append(make('small','解锁题 · '+qTitle(q),'pack-condition'));
    append(card,summary,button('解锁题 · '+qTitle(q)+' · '+statusLabels[proofStatus(q)],()=>goToPackQuestion(q),'route-link'));
    if(packOwned(pack)){
      card.append(make('small',fee?'已经可以使用，无需再付费。':'通过解锁题后自动取得。','pack-condition'));
    }else if(fee){
      appendTollActions(card,fee,passedLines(),!!id,true);
    }else if(engineStatus.passed?.includes(q.id)){
      card.append(collectProofButton(pack.line));
    }
    append(card,make('p',pack.purpose),make('pre',pack.example,'example'));
    const contents=make('details',null,'pack-rules');
    contents.append(make('summary','包内规则 · '+pack.rules.length));
    for(const rule of pack.rules){
      const needs=pack.requires?.[rule];
      const token=make('code',rule+(needs?'（需 '+needs+'）':''));contents.append(token);
    }
    append(card,contents);host.append(card);
  }
  if(id)host.append(button('看全部定理包',()=>openPacks(),'anchor-btn'));
  if(justEarned){
    host.prepend(make('p','已取得「'+packs[0].title+'」。','earned-pack'));
    for(const card of recentTools)host.append(button('同时解锁 · '+card.name+' · 查看用例',()=>openTools('',[card.id]),'route-link'));
  }
  showSheet('pack-sheet');
}
function tollDue(toll){
  return !!toll&&engineStatus.mode!=='creative'&&!engineStatus.paidTolls?.includes(toll.id)&&!engineStatus.waivedTolls?.includes(toll.id);
}
const hintTollsFor=q=>tolls.filter(gate=>gate.hintFor?.includes(q.sourceLine));
function hintPricing(q){
  const levels=hintStepsFor(q),gates=hintTollsFor(q);
  const read=engineStatus.mode==='creative'?levels.length:engineStatus.hintLevels?.[q.id]||0;
  const levelCost=entries=>entries.reduce((sum,entry)=>sum+entry.cost,0);
  return {levels,gates,read,total:levelCost(levels),remaining:levelCost(levels.slice(read))+levelCost(gates.filter(tollDue))};
}
function proofRewardLabel(q){
  const reward=rewardFor(q);
  if(!reward)return '';
  const remaining=rewardFor(q,engineStatus.claimedRewards)?.amount||0;
  const total=mass(reward.amount);
  if(remaining===reward.amount)return total;
  if(!remaining)return total+' · 已发放';
  return total+' · 已发放 '+mass(reward.amount-remaining)+'，剩余 '+mass(remaining);
}
function groupRewardLabel(group,showProgress=false){
  const label='合证奖励 · '+mass(group.amount);
  if(engineStatus.claimedRewards?.includes(group.id))return label+' · 已发放';
  return showProgress?label+' · 已完成 '+groupProgress(group).length+' / '+group.lines.length+' 题':label;
}
function hintRewardNote(q,hasPaidHints){
  const reward=proofRewardLabel(q);
  const labels=[];
  if(reward)labels.push('本题独立奖励 '+reward);
  else if(hasPaidHints)labels.push('本题无独立奖励');
  for(const group of nativeRewardGroups){
    if(group.lines.includes(q.sourceLine))labels.push(groupRewardLabel(group,true));
  }
  return labels.join(' · ');
}
function tollLabel(toll){
  if(engineStatus.paidTolls?.includes(toll.id))return '已开通';
  if(engineStatus.mode==='creative')return '创造模式可进入';
  if(engineStatus.waivedTolls?.includes(toll.id))return '沿用已有进度';
  return '一次支付 '+mass(toll.cost);
}
const relatedLines=gate=>[...gate.lines,...(gate.near||[]),...(gate.after||[]),...(gate.hintFor||[])];
function exercisesUsing(gate){
  return [...new Set([...gate.lines,...gate.grants.flatMap(tool=>usesByTool.get(tool)||[])])];
}
function feeLines(gate){return [...new Set([...relatedLines(gate),...exercisesUsing(gate)])]}
const ownsTool=id=>engineStatus.mode==='creative'||engineStatus.tools?.includes(id);
const canUseTool=id=>hasProofTool(id,ownsTool);
function groupProgress(group){
  const recorded=key=>key&&engineStatus.tools?.includes(key.id);
  const passed=passedLines();
  return group.lines.filter((n,i)=>recorded(group.key)||passed.has(n)||recorded(group.tasks[i].key));
}
function incomeOptions(shortfall,sectionId,exclude=[]){
  if(!(shortfall>0))return null;
  const chapter=library.sectionMap.get(sectionId)?.chapter;
  const choices=[];
  const bonuses=new Map();
  for(const group of nativeRewardGroups){
    if(engineStatus.claimedRewards?.includes(group.id))continue;
    const done=groupProgress(group);
    for(const line of group.lines){
      if(group.lines.every(n=>n===line||done.includes(n)))bonuses.set(line,(bonuses.get(line)||0)+group.amount);
    }
  }
  for(const q of library.byId.values()){
    const section=library.sectionMap.get(q.section);
    const amount=(rewardFor(q,engineStatus.claimedRewards)?.amount||0)+(bonuses.get(q.sourceLine)||0);
    if(!amount||exclude.includes(q.sourceLine)||q.challenge||q.section.includes('experiment')||!isOpen(section)||tollsFor(q).some(tollDue)||!requiredProofTools(q).every(canUseTool)||
      !hasPassed(q)&&!(library.namedInputs.get(q.id)||[]).every(hasPassed))continue;
    choices.push({q,amount,sameChapter:section.chapter===chapter});
  }
  choices.sort((a,b)=>Number(hasPassed(b.q))-Number(hasPassed(a.q))||compareFunding(a,b,shortfall));
  if(!choices.length)return null;
  const details=make('details',null,'income-options');details.append(make('summary','可赚推理素的练习'));
  for(const {q,amount} of choices.slice(0,3)){
    details.append(button(qTitle(q)+' · '+mass(amount),()=>chooseFromIndex(q),'route-link'));
  }
  return details;
}
function toolName(id){
  const pack=packById.get(id);
  const card=theoremCards.find(c=>c.unlock===id);
  const name=pack?.title||card?.name||rewardNames.get(id);
  return name&&!name.includes(id)?name+'（'+id+'）':name||id;
}
function packKeywords(tool){const pack=packById.get(tool);return pack?packTerms(pack):[]}
function proofLink(line){
  const q=byLine.get(line);
  return button(qTitle(q)+' · '+statusLabels[proofStatus(q)],()=>chooseFromIndex(q),'route-link');
}
function passedLines(){return new Set((engineStatus.passed||[]).map(id=>library.byId.get(id)?.sourceLine))}
function missingRequirement(gate,passed){
  if(gate.requires&&!canUseTool(gate.requires))return '先取得「'+toolName(gate.requires)+'」。';
  const pending=gate.after?.filter(n=>!passed.has(n));
  if(pending?.length)return '先完成'+pending.map(n=>'「'+qTitle(byLine.get(n))+'」').join('、')+'。';
  return '';
}
function openUnlocks(scope=null,mode='all'){
  routeMode=mode;routeScope=scope;$('unlock-search').value='';
  $('route-chapter').value=scope?.section?library.sectionMap.get(scope.section).chapter:'';
  $('route-chapter-label').hidden=mode==='all';
  $('route-kind-label').hidden=mode!=='constructions';$('route-kind').value='';
  for(const tab of $('route-tabs').querySelectorAll('button'))tab.setAttribute('aria-pressed',String(tab.dataset.mode===mode));
  renderUnlocks();showSheet('unlock-sheet');
}
async function purchaseRoute(gate){
  await busy(async()=>{
    const balance=engineStatus.amount;
    engineStatus=await rpc('purchase',{gateId:gate.id});
    const received=engineStatus.newTools||[];
    engineDirty=true;const stored=await queueSave(true);renderPage(true);renderTarget();renderUnlocks();
    if(!stored)throw Error('这次购买已在工作台生效，本地保存失败。请在关闭前导出存档。');
    if(gate.hint){
      const pane=$(activeSheet==='hint-sheet'?'hint-pane':'unlock-routes');
      const card=pane.querySelector('[data-gate="'+gate.sourceLine+'"]');
      if(card)card.open=true;
    }
    const paid=balance-engineStatus.amount;
    const summary=paid?'已支付 '+mass(paid)+'，已开通「'+gate.title+'」。':'已开通「'+gate.title+'」。';
    toast(summary);
    const packId=gate.grants.find(id=>packById.has(id));
    const shown=received.length&&introduce(received,engineStatus);
    if(!shown&&activeSheet==='pack-sheet'&&packId)openPacks(packId);
  });
}
function showToll(host,gate,passed,expanded,costIndex=false){
  const pack=theoremPacks.find(p=>p.fee===gate);
  const owned=pack&&packOwned(pack),open=!tollDue(gate)||owned;
  const card=make('details',null,'ref-card unlock-route');card.open=expanded;
  card.dataset.gate=String(gate.sourceLine);
  const type=feeKind(gate);
  const price=mass(gate.cost,3);
  card.append(make('summary',gate.title+' · '+(costIndex?type+' · ':gate.hint?'进阶提示 · ':'')+
    (open?(costIndex?price+' · ':'')+(owned?'已取得':tollLabel(gate)):price)));
  if(pack)card.firstElementChild.append(make('small','解锁题 · '+qTitle(byLine.get(pack.line)),'pack-condition'));
  const tools=visibleTools(gate.grants);
  if(gate.description)card.append(make('p',gate.description));
  if(tools.length&&!pack)card.append(make('p','取得工具　'+tools.map(toolName).join('、')));
  if(gate.requires)card.append(button('所需工具 · '+toolName(gate.requires),()=>openUnlocks({tool:gate.requires}),'route-link'));
  if(gate.after?.length)append(card,make('small',pack?'通过后可购买':'先完成以下练习'),...gate.after.map(proofLink));
  if(costIndex){
    const linked=(gate.hintFor||gate.near||gate.lines).filter(line=>!gate.after?.includes(line));
    if(linked.length&&!pack){
      card.append(make('small',gate.hint?'对应练习':gate.lines.length?'从这道练习进入':'在这里用得上'),proofLink(linked[0]));
    }
    const uses=exercisesUsing(gate);
    if(uses.length){
      const details=make('details');details.append(make('summary','使用这项权限的练习 · '+uses.length+' 题'));
      details.ontoggle=()=>{
        if(details.open&&details.childElementCount===1)details.append(...uses.map(proofLink));
      };
      card.append(details);
    }
  }
  if(gate.hint&&open)for(const paragraph of gate.hint.split('\n\n'))card.append(make('p',paragraph,'detail'));
  if(!owned)appendTollActions(card,gate,passed,expanded);
  host.append(card);
}
function appendTollActions(card,gate,passed,expanded,statusShown=false){
  const open=!tollDue(gate);
  if(!open||gate.grants.some(tool=>!ownsTool(tool))){
    const required=open?'':missingRequirement(gate,passed);
    const shortage=!open&&engineStatus.amount<gate.cost;
    if(!statusShown&&(required||shortage))card.append(make('p',required||'还差 '+mass(gate.cost-engineStatus.amount)+'。','economy-note'));
    if(shortage&&!required){
      const offerExercises=()=>{
        if(!card.open)return;
        card.removeEventListener('toggle',offerExercises);
        append(card,incomeOptions(gate.cost-engineStatus.amount,byLine.get(relatedLines(gate)[0])?.section,gate.hintFor));
      };
      if(expanded)offerExercises();else card.addEventListener('toggle',offerExercises);
    }
    const purchase=button(open?'取得已解锁内容':'支付 '+mass(gate.cost,3)+' 开通',()=>purchaseRoute(gate),'primary');
    purchase.disabled=!!required||shortage;card.append(purchase);
  }
}
function renderCourseIndex(host,query){
  const filter=$('route-chapter').value;
  const includeSection=query?null:routeScope?.section;
  const matches=(...words)=>!query||words.flat().join(' ').toLowerCase().includes(query);
  const grouped=new Map(),passed=passedLines();
  function add(lines,draw){
    const locations=[...new Set(lines.map(n=>byLine.get(n).section))];
    const section=locations.find(id=>(!includeSection||includeSection===id)&&(!filter||library.sectionMap.get(id).chapter===filter));
    if(!section)return;
    if(!grouped.has(section))grouped.set(section,[]);
    grouped.get(section).push(draw);
  }
  if(routeMode==='constructions'){
    const selectedKind=$('route-kind').value;
    for(const entry of constructions){
      const lines=sourceLines(entry),kind=constructionKinds[entry.kind];
      if(selectedKind==='named'&&!namesAfterProof(entry))continue;
      if(selectedKind&&selectedKind!=='named'&&selectedKind!==entry.kind)continue;
      if(!query&&routeScope?.line&&!lines.includes(routeScope.line))continue;
      if(!matches(entry.symbol,kind,entry.reason,entry.tools,lines.map(n=>qTitle(byLine.get(n)))))continue;
      add(lines,host=>{
        const card=make('details',null,'ref-card unlock-route');card.dataset.construction=String(entry.line);
        card.open=!!query||!!routeScope?.line;
        append(card,make('summary',entry.symbol+' · '+kind),make('p',entry.reason),...lines.map(proofLink));
        host.append(card);
      });
    }
  }else{
    for(const gate of tolls){
      const lines=feeLines(gate);
      const type=feeKind(gate);
      if(!matches(gate.title,type,mass(gate.cost,3),gate.cost+' µg',gate.grants,gate.grants.flatMap(packKeywords),lines.map(n=>qTitle(byLine.get(n)))))continue;
      add(lines,parent=>showToll(parent,gate,passed,false,true));
    }
    for(const q of byLine.values()){
      const line=q.sourceLine,{levels,read,total,remaining}=hintPricing(q);if(!levels.length)continue;
      const tiered=levels.length>1;
      const labels=levels.map((level,i)=>i<read?level.title:level.preview||level.title);
      if(!matches('选读提示 分步提示 付费讲解',qTitle(q),q.target,mass(total),labels,levels.map(l=>l.preview||'')))continue;
      add([q.sourceLine],parent=>{
        const card=make('details',null,'ref-card unlock-route');
        card.dataset.workedHint=String(line);
        const label=tiered?(line===mulZAssistance.line?'构造整数乘法':'分级讲解'):labels[0];
        card.append(make('summary',label+' · '+qTitle(q)+' · '+(tiered?'合计 ':'')+mass(total)+(read===levels.length?' · 已开放':read?' · 剩余 '+mass(remaining):'')));
        if(tiered)for(const [i,level] of levels.entries())card.append(make('small',labels[i]+' · '+mass(level.cost)+(i<read?' · 已开放':'')));
        card.append(button(qTitle(q)+' · 查看本题提示',()=>openQuestionHints(q),'route-link'));
        parent.append(card);
      });
    }
  }
  if(includeSection||routeScope?.line)host.append(button('查看全书',()=>openUnlocks(null,routeMode),'anchor-btn'));
  for(const section of sections){
    const rows=grouped.get(section.id);if(!rows)continue;
    const chapter=chapters.find(ch=>ch.id===section.chapter);
    host.append(make('h3',chapter.label+' · '+section.title,'route-section'));
    for(const draw of rows)draw(host);
  }
  if(!grouped.size)host.append(make('p','这一范围里没有匹配的条目。'));
}
function collectProofButton(line){
  return button('从已通过的练习取得',()=>busy(async()=>{
    engineStatus=await rpc('collectProofUnlock',{id:byLine.get(line).id});
    engineDirty=true;queueSave();renderUnlocks();renderTarget();renderPage(true);
    const added=engineStatus.newTools||[];
    const shown=added.length&&introduce(added,engineStatus);
    if(!shown&&activeSheet==='pack-sheet')openPacks(packsFor(byLine.get(line))[0]?.id);
  }),'primary');
}
function renderUnlocks(){
  const host=clear('unlock-routes'),passed=passedLines(),query=$('unlock-search').value.trim().toLowerCase();
  if(routeMode!=='all'){renderCourseIndex(host,query);return}
  const scope=query?null:routeScope;
  if(scope)host.append(button('查看全部解锁路线',()=>openUnlocks(),'anchor-btn'));
  let count=0;
  const match=(title,tools,lines)=>!query||[title,...tools,...tools.map(toolName),...tools.flatMap(packKeywords),...lines.map(line=>qTitle(byLine.get(line)))].join(' ').toLowerCase().includes(query);
  for(const gate of tolls){
    if(scope&&(scope.gate&&gate.id!==scope.gate||scope.line&&!relatedLines(gate).includes(scope.line)||scope.tool&&!gate.grants.includes(scope.tool)))continue;
    if(!match(gate.title,gate.grants,relatedLines(gate)))continue;
    showToll(host,gate,passed,!!scope);count++;
  }
  for(const route of proofUnlocks){
    const tools=visibleTools(route.tools);
    if(!tools.length||scope&&(scope.gate||scope.tool&&!tools.includes(scope.tool)||scope.line&&!route.lines.includes(scope.line)))continue;
    if(!match('',tools,route.lines))continue;
    const card=make('details',null,'ref-card unlock-route');card.open=!!scope;
    append(card,make('summary',tools.map(toolName).join('、')+' · '+(tools.every(ownsTool)?'已取得':'凭证明解锁')),
      route.lines.length>1?make('small','以下 '+route.lines.length+' 道练习都通过后即可取得。'):null,
      ...route.lines.map(proofLink));
    const pack=tools.map(id=>packById.get(id)).find(Boolean);
    if(pack)card.firstElementChild.append(make('small','解锁题 · '+qTitle(byLine.get(pack.line)),'pack-condition'));
    for(const entry of constructionsByLine.get(route.lines[0])||[]){
      if(entry.tools.some(id=>tools.includes(id)))card.append(make('p',entry.reason));
    }
    if(!tools.every(ownsTool)&&route.lines.every(n=>passed.has(n))){
      card.append(collectProofButton(route.lines[0]));
    }
    host.append(card);count++;
  }
  for(const [id,uses] of library.usesOfDefinition){
    const q=library.byId.get(id),name=q.name.slice(2);
    if(scope&&(scope.gate||scope.tool&&scope.tool!==name||scope.line&&scope.line!==q.sourceLine))continue;
    if(!match(name,[],[q.sourceLine]))continue;
    const card=make('details',null,'ref-card unlock-route');card.open=!!scope;
    append(card,make('summary',name+' · 自己构造的定义'),proofLink(q.sourceLine),
      make('p','在类型层保存的定义会随存档保留。下面的题面会直接引用 '+name+'。'),
      ...uses.map(other=>proofLink(other.sourceLine)));
    host.append(card);count++;
  }
  if(!count)host.append(make('p','没有找到匹配的解锁路线。'));
}
function updateWallet(){
  if(!Number.isFinite(engineStatus.amount))return;
  const value='当前推理素：'+mass(engineStatus.amount);
  if($('wallet').textContent!==value)$('wallet').textContent=value;
  for(const note of $('page').querySelectorAll('.pack-offer')){
    note.querySelector('.pack-status').textContent=packState(packById.get(note.dataset.pack));
  }
}
function achievementNotice(previous,status){
  if(status.mode==='creative')return '';
  const known=new Set(previous.achievements||[]);
  const fresh=(status.achievements||[]).filter(name=>!known.has(name));
  if(!fresh.length)return '';
  const names=fresh.slice(0,2).map(name=>'「'+name+'」').join('、');
  return '获得成就'+names+(fresh.length>2?'等 '+fresh.length+' 项':'')+'。';
}
function renderPage(preserve=false){
  const s=sec();if(!s)return;
  const scroll=$('book').scrollTop,page=clear('page'),ch=chapters.find(c=>c.id===s.chapter);
  const siblings=library.byChapter.get(s.chapter),number=siblings.indexOf(s)+1;
  $('crumb').textContent=ch.label+' · '+ch.title;
  const starred=book.bookmarks.includes(s.id);
  const disclosure=(element,key)=>{
    const id=s.id+'/'+key;element.open=!!book.disclosures[id];
    element.ontoggle=()=>{if(element.isConnected&&element.open!==!!book.disclosures[id]){book.disclosures[id]=element.open;queueSave()}};
  };
  $('bookmark').textContent=starred?'★':'☆';$('bookmark').setAttribute('aria-pressed',String(starred));
  append(page,make('div',ch.label+'  /  第 '+number+' 节','folio'),make('h1',s.title),make('p',s.lead,'lead'));
  const qs=library.bySection.get(s.id),summary=counts(qs);
  function jumpToExercises(missingOnly){
    onlyMissing=missingOnly;renderPage(true);
    $('page').querySelector('.practice-head')?.scrollIntoView({block:'start'});
  }
  const shortcut=make('nav',null,'section-shortcuts');
  shortcut.setAttribute('aria-label','本节题目');
  append(shortcut,button('查看 '+qs.length+' 题',()=>jumpToExercises(false)),
    pendingButton(summary.pending,()=>jumpToExercises(true)));
  const keys=unitsFor(s).flatMap(g=>g.questions).filter(q=>isKeyQuestion(q)&&!hasPassed(q));
  const key=keys.find(q=>requiredProofTools(q).every(canUseTool)&&!tollsFor(q).some(tollDue))||keys[0];
  if(key)shortcut.append(button('下一道关键题',()=>selectQuestion(key.id,true)));
  page.append(shortcut);
  if(number===1){
    const [title,intro]=chapterIntros[ch.id];
    const opening=make('details',null,'toolbox reading');
    disclosure(opening,'chapter-intro');
    append(page,append(opening,make('summary','本章导读 · '+title),make('p',intro)));
  }
  if(s.visual)append(page,figure(s.visual));
  const prose=make('div',null,'prose');
  for(const b of s.blocks||[]){
    if(b.exercise)continue;
    append(prose,make('h2',b.title),make('p',b.text));if(b.example)prose.append(make('pre',b.example));
  }
  page.append(prose);
  const referenceNav=make('nav',null,'section-shortcuts');referenceNav.setAttribute('aria-label','本节查阅');
  const constructionCount=new Set(qs.flatMap(q=>constructionsByLine.get(q.sourceLine)||[])).size;
  if(constructionCount)referenceNav.append(button('本节构造与记号 · '+constructionCount,()=>openUnlocks({section:s.id},'constructions'),'anchor-btn'));
  const feeCount=tolls.filter(gate=>feeLines(gate).some(n=>byLine.get(n).section===s.id)).length+
    qs.filter(q=>hintStepsFor(q).length).length;
  if(feeCount)referenceNav.append(button('本节推理素花费 · '+feeCount,()=>openUnlocks({section:s.id},'costs'),'anchor-btn'));
  if(referenceNav.childElementCount)page.append(referenceNav);
  for(const reading of courseReadings.filter(r=>r.section===s.id&&!r.exercise)){
    const d=readingDetails(reading);
    disclosure(d,reading.title);
    page.append(d);
  }
  if(s.tools?.length){
    const d=make('details',null,'toolbox');disclosure(d,'tools');d.append(make('summary','本节工具与用法 · '+s.tools.length));
    const list=make('ul');for(const t of s.tools){const li=make('li');append(li,make('strong',t.name+'　'),document.createTextNode(t.text||''));if(t.example)li.append(make('div',t.example,'example'));list.append(li)}
    append(page,append(d,list));
  }
  const related={ 'first-sub':['first-scope'],'sets-ext':['first-sub','first-quant'],'sets-pairs':['sets-build','sets-int'],
    'sets-int':['sets-pairs','arith-rec'],'arith-prime':['arith-order','arith-ind'],'arith-signed':['sets-int','arith-rec'],
    'arith-experiment':['arith-ind'],'arith-fractions':['arith-signed','arith-prime'],
    'arith-cuts':['arith-fractions'],'arith-limits':['arith-cuts','arith-fractions'],
    'tt-winding':['tt-circle','tt-int','tt-levels'],'tt-interval':['tt-transport','tt-univalence'],
    'tt-higher':['tt-transport','tt-circle','tt-winding'],'tt-tree':['tt-list'],'tt-infinite':['tt-equivalence','sets-infinite'] }[s.id];
  if(related){
    const nav=make('nav',null,'related');nav.setAttribute('aria-label','相关小节');nav.append(make('small','关联阅读'));
    for(const id of related){const linked=library.sectionMap.get(id);if(linked)nav.append(button(linked.title,()=>readSection(id),'anchor-btn'))}
    page.append(nav);
  }
  const practice=make('div',null,'practice-head');
  const filter=button(onlyMissing?'显示全部':'只看未通过',()=>{
    onlyMissing=!onlyMissing;renderPage(true);
    document.querySelector('.practice-head button')?.focus({preventScroll:true});
  });
  filter.setAttribute('aria-pressed',String(onlyMissing));
  append(page,append(practice,make('h2','本节练习','section-title'),progressTally(summary),filter));
  for(const g of unitsFor(s)){
    const remaining=g.questions.filter(q=>!hasPassed(q));
    const visible=onlyMissing?remaining:g.questions;
    if(!visible.length)continue;
    const part=make('section',null,'exercise-group');part.id=g.id;part.tabIndex=-1;
    append(part,make('h3',g.title),progressTally(counts(g.questions)),make('p',g.intro));
    const groupTolls=new Set(g.questions.flatMap(tollsFor));
    for(const toll of groupTolls){
      const prefix=g.questions.every(q=>tollsFor(q).includes(toll))?'本组练习':'本组部分练习';
      part.append(button(prefix+' · '+toll.title+' · '+tollLabel(toll),()=>openUnlocks({gate:toll.id}),'anchor-btn'));
    }
    const list=make('div',null,'question-list');
    for(const [index,q] of g.questions.entries()){
      const shown=!onlyMissing||!hasPassed(q);
      if(shown){
        const row=questionRow(q,()=>selectQuestion(q.id));
        if(purposes[q.sourceLine])row.append(make('small',purposes[q.sourceLine],'question-purpose'));
        row.append(...unlockNotes(q));
        list.append(row);
      }
      for(const pack of packsFor(q)){
        if(shown||!packOwned(pack))list.append(packPreview(pack,index+1));
      }
    }
    append(page,append(part,list));
  }
  if(onlyMissing&&!summary.pending)page.append(make('p','本节所有题目都已通过。'));
  const end=make('div',null,'page-end'),next=siblings[number];
  for(const q of qs.filter(q=>library.routeKeys.has(q.id)))end.append(make('small','开节题 · '+qTitle(q)));
  const unfinished=qs.filter(q=>q.id!==book.question&&!hasPassed(q));
  const missing=unfinished.find(q=>!q.challenge)||unfinished[0];
  if(missing)end.append(button(missing.challenge?'查看本节探索题':'继续本节未通过题',()=>selectQuestion(missing.id,true)));
  end.append(next?button('下一节　›',()=>readSection(next.id)):button('查看全书目录',()=>openIndex()));page.append(end);
  if(preserve)$('book').scrollTop=scroll;
}
function hintsState(q){return book.hints[q.id]??={open:false,steps:[],details:[]}}
function toggleIndex(arr,n,on){if(on&&!arr.includes(n))arr.push(n);if(!on&&arr.includes(n))arr.splice(arr.indexOf(n),1)}
const hasFormalExample=q=>!q.challenge&&(q.kind==='p'||q.kind==='d');
function referenceStep(q,state){
  if(!hasFormalExample(q))return null;
  if(!examples){
    const wait=make('p','正在读取这道题的证明表…','progress-intro');
    wait.setAttribute('role','status');
    examplesRequest??=Promise.all([
      fetch('content/classic-walkthroughs.json'),
      import('../solutions/passages/hints.mjs')
    ]).then(async ([response,{hintSheets}])=>{
      if(!response.ok)throw Error('无法读取证明表');
      const raw=await response.json(),cache=new Map();
      examples=line=>{
        if(!cache.has(line))cache.set(line,hintSheets(line,raw[line]||[]));
        return cache.get(line);
      };
    }).catch(error=>{examplesRequest=null;throw error;});
    examplesRequest.then(()=>{
      if(wait.isConnected)wait.replaceWith(referenceStep(q,state)||'');
    },()=>{
      if(wait.isConnected)wait.replaceChildren('读取证明表失败。',button('重新读取',()=>wait.replaceWith(referenceStep(q,state))));
    });
    return wait;
  }
  const sheets=examples(q.sourceLine);
  if(!sheets?.length)return null;
  const d=make('details',null,'step');d.open=!!state.walkthrough;
  d.append(make('summary','逐步推演这道题'));
  const tools=sheets.flatMap(sheet=>sheet.tools||[]);
  const usedPacks=theoremPacks.filter(pack=>tools.some(group=>group.includes(pack.id))).map(pack=>pack.id);
  if(usedPacks.length){
    const note=make('div',null,'pack-preview');
    note.append(make('small','这份示范引用了下面的定理包。点包名可以查看对应的解锁练习。'));
    for(const id of usedPacks){
      const pack=theoremPacks.find(p=>p.id===id);
      note.append(button(packLabel(pack),()=>openPacks(pack.id),'pack-name'));
      if(!packOwned(pack))note.append(make('small',packRequirement(pack)));
    }
    d.append(note);
  }
  const prerequisites=[...new Set(sheets.flatMap(sheet=>sheet.requires||[]))];
  if(prerequisites.length){
    const note=make('div',null,'pack-preview');
    note.append(make('small','这份证明会调用下列练习里得到的引理。'));
    for(const line of prerequisites)note.append(proofLink(line));
    d.append(note);
  }
  const missing=tools.filter(group=>!group.some(id=>canUseTool(id)||usedPacks.includes(id)));
  if(missing.length){
    const note=make('div',null,'pack-preview');
    note.append(make('small','这份证法还用到了以下工具。点名称可以查到解锁它的练习。'));
    for(const group of missing){
      const row=make('div');
      group.forEach((id,i)=>{if(i)row.append(' 或 ');row.append(button(toolName(id),()=>openUnlocks({tool:id}),'pack-name'))});
      note.append(row);
    }
    d.append(note);
  }
  d.append(make('p',sheets.length===1?'从一张空表起步。每次输入一行，再和下方的结果对照。':'按下拉菜单的顺序逐表推演。换表时点表签旁的加号开一张空表。同一表内换到下一段说明时，保留已经写下的行。命令 m 会把引理记入规则库，下一张表可以直接用。'));
  let sheetIndex=Math.min(Math.max(0,state.demoSheet||0),sheets.length-1);
  const picker=make('select');picker.setAttribute('aria-label','选择示范中的引理或主证明');
  sheets.forEach((s,i)=>{
    const title=/^引理 \d+$/.test(s.title)?sharedRuleLabel(s.rule,s.statement)||(s.groups?.length===1&&s.groups[0].title)||s.title:s.title;
    const o=make('option',(i+1)+'. '+title);o.value=String(i);picker.append(o);
  });
  picker.value=String(sheetIndex);
  const statement=make('p',null,'progress-intro');
  if(sheets.length>1)append(d,picker,statement);
  const explanation=make('p',null,'detail'),meaning=make('div',null,'progress-intro');
  d.append(explanation,meaning);
  const count=make('small'),command=make('pre',null,'example'),result=make('p'),actions=make('div',null,'target-actions');
  const previous=button('上一步',()=>show(step-1)),next=button('下一步',()=>{
    if(step<sheets[sheetIndex].commands.length-1)show(step+1);
    else {picker.value=String(sheetIndex+1);picker.onchange()}
  });
  const copy=button('复制这一步',async()=>{
    try{await navigator.clipboard.writeText(command.textContent);toast('已复制，可粘贴到推理台的输入栏。')}
    catch{const range=document.createRange();range.selectNodeContents(command);getSelection().removeAllRanges();getSelection().addRange(range);toast('已选中命令，可按 Ctrl+C 复制。')}
  });
  const fillStatus=make('p',null,'progress-intro');fillStatus.setAttribute('role','status');
  const canFill=()=>active&&!book.preview&&book.question===q.id&&book.layer==='fs'&&['p','d'].includes(q.kind);
  const fill=button('填入推理栏',()=>busy(async()=>{
    if(!canFill()||step<0)return;
    try{await rpc('fillProofLine',{id:q.id,text:command.textContent})}
    catch(error){fillStatus.hidden=false;fillStatus.textContent=error.message;return}
    engineDirty=true;queueSave();
    if(activeSheet==='hint-sheet'){closeSheet(false);mobilePane(true)}
    toast('已填入推理栏。核对后按回车或点「执行」。');
  }));
  append(actions,previous,next,copy,fill);append(d,count,command,result,actions,fillStatus);
  let step=state.demoStep??-1;
  picker.onchange=()=>{sheetIndex=Number(picker.value);state.demoSheet=sheetIndex;show(-1);queueSave()};
  function show(index){
    const sheet=sheets[sheetIndex],{commands,results}=sheet;
    statement.hidden=!sheet.statement;
    statement.textContent=sheet.statement?'本表要证　'+sheet.statement:'';
    step=Math.max(-1,Math.min(commands.length-1,index));state.demoStep=step;
    const stage=sheet.groups?.findLast(g=>g.start<=Math.max(0,step));
    explanation.textContent=stage?stage.title+'。'+stage.why:sheet.why||classicLemmaReading(sheet.statement)?.[1]||'';
    explanation.hidden=!explanation.textContent;
    const note=sheet.rowNotes?.[step];
    meaning.hidden=!note;
    meaning.textContent=note?.text||'';
    if(note?.source)meaning.append('　'+note.name+'（见表 '+(note.source.index+1)+'）');
    if(note?.supply!=null)meaning.append('　由表 '+(note.supply+1)+' 的 p'+step+' 提供。');
    previous.disabled=step<0;copy.disabled=step<0;
    fill.disabled=step<0||!canFill();
    fillStatus.hidden=step<0||canFill();
    fillStatus.textContent=canFill()?'':'进入本题的推理工作台后，就可以把这一步填入输入栏。';
    const last=step===commands.length-1;
    next.disabled=last&&sheetIndex===sheets.length-1;
    next.textContent=last&&sheetIndex<sheets.length-1?'去下一张表':step<0?'看第一步':'下一步';
    count.textContent=step<0?'共 '+commands.length+' 步':'第 '+(step+1)+' / '+commands.length+' 步';
    command.hidden=result.hidden=step<0;
    command.textContent=step<0?'':commands[step];result.textContent=step<0?'':results[step];
    if(d.isConnected)queueSave();
  }
  d.ontoggle=()=>{if(d.isConnected&&!!state.walkthrough!==d.open){state.walkthrough=d.open;queueSave()}};
  show(step);return d;
}
function hintAccess(q){
  const levels=hintStepsFor(q),gates=hintTollsFor(q);
  return engineStatus.mode==='creative'||engineStatus.legacyHintLessons?.includes(q.id)||
    (levels.length>0&&(engineStatus.hintLevels?.[q.id]||0)>=levels.length)||
    (gates.length>0&&gates.every(g=>!tollDue(g)))||(!levels.length&&!gates.length);
}
function renderHints(){
  const q=current(),host=clear('hint-pane');if(!q)return;
  const state=hintsState(q);host.hidden=!state.open||!Number.isFinite(engineStatus.amount);
  if(host.hidden)return;
  append(host,make('h3',qTitle(q)),append(make('section',null,'reflection'),
    append(make('h4','先想一想'),make('small','免费')),make('p',reflectionQuestions[q.sourceLine],'reflection-question')),
    make('pre',questionStatement(q),'example'));
  const localOpen=hintAccess(q);
  const pricing=hintPricing(q);
  if(q.challenge)host.append(button('查看探索题说明',()=>openChallenge(q),'anchor-btn'));
  const rewardNote=hintRewardNote(q,pricing.levels.length||pricing.gates.length);
  if(rewardNote)host.append(make('p',rewardNote,'economy-note'));
  if(pricing.remaining)host.append(make('p','未开放的提示共 '+mass(pricing.remaining)+' · 当前推理素 '+mass(engineStatus.amount),'economy-note'));
  for(const gate of pricing.gates)showToll(host,gate,passedLines(),false);
  if(pricing.levels.length)renderPaidHints(host,q,pricing);
  if(!q.challenge&&localOpen&&q.reading&&!q.steps.some(step=>step.title===q.reading||step.hint===q.reading))host.append(make('p',q.reading,'progress-intro'));
  if(!q.challenge&&localOpen)q.steps.forEach((step,i)=>{
    const d=make('details',null,'step');d.open=state.steps.includes(i);
    const deeper=make('details');deeper.open=state.details.includes(i);
    append(deeper,make('summary','展开这一步的做法'),make('p',step.detail,'detail'));
    append(d,make('summary',String(i+1)+'. '+step.title),make('p',step.hint),deeper);
    d.ontoggle=()=>{if(!d.isConnected||state.steps.includes(i)===d.open)return;toggleIndex(state.steps,i,d.open);queueSave()};
    deeper.ontoggle=()=>{if(!deeper.isConnected||state.details.includes(i)===deeper.open)return;toggleIndex(state.details,i,deeper.open);queueSave()};host.append(d);
  });
  if(localOpen){
    append(host,referenceStep(q,state));
    for(const reading of courseReadings.filter(r=>r.exercise===q.sourceLine))host.append(readingDetails(reading));
    const guideLink=make('a','打开本题的逐题攻略','solution-link');
    guideLink.href='guide.html#q-'+q.sourceLine;guideLink.target='_blank';guideLink.rel='opener';host.append(guideLink);
  }
  const note=make('textarea');note.value=book.notes[q.id]||'';note.rows=2;note.placeholder='记下已证引理或卡住的子目标…';note.setAttribute('aria-label','本题证明笔记');
  note.oninput=()=>{book.notes[q.id]=note.value;queueSave()};host.append(note);
  const saveDraft=button('暂存本题推演',()=>busy(async()=>{
    book.drafts[q.id]=await rpc('draft');queueSave();renderHints();toast('已暂存本题推演。');
  }));
  const resume=button('恢复本题推演',()=>busy(async()=>{
    const draft=book.drafts[q.id];
    const note=await resumeQuestionDraft(draft,!!draft.proof);
    engineDirty=true;queueSave();toast(note);
  }));resume.disabled=!book.drafts[q.id];
  append(host,saveDraft,resume);
}
function renderPaidHints(host,q,{levels,read:available}){
  const integer=q.sourceLine===mulZAssistance.line;
  const box=make('section',null,'construction-help');
  const tiered=levels.length>1;
  box.append(make('h3',integer?'整数乘法 · 逐级提示':tiered?'逐级提示':'选读讲解'));
  if(tiered)box.append(make('p','每次只支付当前这一档的费用。读到能继续证明就可以停下。'));
  levels.forEach((level,i)=>{
    const card=make('details',null,'ref-card');
    const unlocked=i<available,price=level.cost;
    card.dataset.hintLevel=String(i+1);
    card.append(make('summary',(tiered?(i+1)+' · ':'')+(unlocked?level.title:level.preview||level.title)+' · '+(unlocked?'已开放':mass(price))));
    if(!unlocked&&!tiered){
      const contents=['本题的 '+q.steps.length+' 个推导要点'];
      if(level.paragraphs)contents.push('难点详解');
      if(hasFormalExample(q))contents.push('可逐行输入的推理示范');
      card.append(make('p','购买后可读'+contents.join('、')+'。'));
    }
    if(!unlocked&&level.part&&i===levels.length-1)card.append(make('p','买到这一级，也会开放下方的全题推导要点。'));
    if(unlocked){
      for(const paragraph of level.paragraphs??(level.text?[level.text]:[]))card.append(make('p',paragraph));
      if(level.local)card.append(make('p','下方已展开本题的讲解目录。'));
      if(integer&&i===0){
        card.append(make('pre','固定 x=3\n第二个参数 y     −2    −1     0     1     2\nf(3,y)          −6    −3     0     3     6','example'),
          make('p','往右一格，结果加 3。往左一格，结果加 −3。题目要你给出一个满足两条递推式的函数，所以可以自己选 f(x,0)=0 作为起点。'));
      }
      if(level.rows?.length){
        card.append(make('small','完整证明有 '+level.rows.length+' 行。类型层会逐行核对，其中两行可能需要一两分钟。已有草稿会保留。'));
        const missing=mulZAssistance.requiredTools.filter(tool=>!canUseTool(tool));
        if(missing.length){
          card.append(make('small','这份解答会用到以下尚未取得的工具'));
          for(const id of missing)card.append(button(toolName(id),()=>openUnlocks({tool:id}),'route-link'));
        }else{
          card.append(button('把完整解答添加到类型层草稿',()=>busy(async()=>{
            await rpc('appendWorkedProof',{id:q.id});engineDirty=true;queueSave();
            feedback='解答已在类型层草稿中。各行复核完毕后，点击“验证证明”提交。';
            await presentLayer('tt');closeSheet(false);mobilePane(true);renderTarget();toast(feedback);
          }),'primary'));
        }
      }
      for(const [index,row] of (level.rows||[]).entries()){
        const name=row.includes(':=')?row.split(':=')[0].trim():'提交的证明项';
        const milestone=mulZMilestones.find(group=>group.start===name);
        if(milestone)card.append(make('h4',milestone.title),make('p',milestone.text));
        const code=make('pre',row,'example'),part=make('details',null,'solution-row');
        const copy=button('复制这一行',async()=>{
          try{await navigator.clipboard.writeText(row);toast('已复制。请粘贴到类型层的新行中。')}
          catch{const r=document.createRange();r.selectNodeContents(code);getSelection().removeAllRanges();getSelection().addRange(r);toast('已选中，可按 Ctrl+C 复制。')}
        });
        append(card,append(part,make('summary',(index+1)+' · '+name),code,copy));
      }
    }else if(i===available){
      const buy=button('支付 '+mass(price)+' 阅读',()=>busy(async()=>{
        engineStatus=await rpc('purchaseHint',{id:q.id,level:i+1});engineDirty=true;
        const stored=await queueSave(true);
        renderTarget();const opened=$('hint-pane').querySelector('[data-hint-level="'+(i+1)+'"]');
        if(!stored)throw Error('提示已在工作台开放，本地保存失败。请在关闭前导出存档。');
        if(opened)opened.open=true;toast(tiered?'这一级提示已开放。':'已购买讲解，可以随时回来读。');
      }),'primary');
      buy.disabled=engineStatus.amount<price;
      if(buy.disabled)append(card,make('p','还差 '+mass(price-engineStatus.amount)+'。也可以直接尝试这道题。'),incomeOptions(price-engineStatus.amount,q.section,[q.sourceLine]));
      card.append(buy);
    }else card.append(make('p','读过上一级后即可打开。'));
    box.append(card);
  });
  host.append(box);
}
function renderTarget(){
  const root=clear('target'),q=current();if(!q)return;
  $('guide-link').href='guide.html#q-'+q.sourceLine;
  updateWallet();
  const translated=proofTarget(q);
  const top=make('div',null,'target-top');append(top,make('span',(translated?.includes('⊢')?'规则':kindLabel[q.kind])+'  /  '+qTitle(q)),questionBadges(q,root));
  const actions=make('div',null,'target-actions');
  const toll=tollsFor(q).find(tollDue);
  const missing=requiredProofTools(q).find(id=>!canUseTool(id)&&!toll?.grants.includes(id));
  let submit,notice='',canSubmit=true;
  if(missing){
    const source=proofUnlocks.find(route=>route.tools.includes(missing));
    const prerequisite=source?.lines.map(line=>byLine.get(line)).find(other=>!hasPassed(other));
    notice='本题会用到「'+toolName(missing)+'」。'+(prerequisite?'先完成「'+qTitle(prerequisite)+'」。':'请先取得这项工具。');
    submit=button(prerequisite?'去做前置题':'查看解锁条件',()=>prerequisite?chooseFromIndex(prerequisite):openUnlocks({tool:missing}),'primary');
  }else if(toll){
    const requirement=missingRequirement(toll,passedLines());
    if(requirement){
      notice=requirement;
      submit=button('查看前置条件',()=>openUnlocks({gate:toll.id}),'primary');
    }else if(engineStatus.amount<toll.cost){
      notice=toll.title+'需 '+mass(toll.cost)+'，还差 '+mass(toll.cost-engineStatus.amount)+'。';
      submit=make('button','推理素不足','primary');
      canSubmit=false;
    }else{
      notice=toll.title+'只收一次。当前余额 '+mass(engineStatus.amount)+'。';
      submit=button('支付 '+mass(toll.cost)+' 并进入',()=>selectQuestion(q.id,false,true,true),'primary');
    }
  }else submit=book.preview?button('进入本题',()=>selectQuestion(q.id,false),'primary'):button(q.kind==='t:='?'检查定义':'验证证明',()=>busy(check),'primary');
  submit.disabled=!active||!canSubmit;
  function showHints(){
    if(activeSheet==='hint-sheet'){closeSheet();return}
    showSheet('hint-sheet');
  }
  const hintButton=button(activeSheet==='hint-sheet'?'收起提示':'分步提示',showHints);
  hintButton.title='先看本题的免费设问';
  append(actions,submit,hintButton,
    button('定理与术语速查',()=>openTools()),button('回到题目',()=>goToQuestion(q)));
  if(constructionsByLine.has(q.sourceLine))actions.append(button('本题与记号的关系',()=>openUnlocks({line:q.sourceLine},'constructions'),'anchor-btn'));
  for(const pack of packsFor(q)){
    actions.append(button(packLabel(pack),()=>openPacks(pack.id),'pack-name'));
  }
  const statement=questionStatement(q);
  const typeSymbols={'->':' → ','~=':' ≃ ','===':' ≡ '};
  const math=q.kind==='t'?statement.replace(/===|->|~=/g,t=>typeSymbols[t]):statement;
  const original=q.statement??q.target;
  const formula=make('div',math,'formula');formula.title=statement;
  actions.append(button('复制原式',async()=>{try{await navigator.clipboard.writeText(original);toast('已复制公式。')}catch{const r=document.createRange();formula.textContent=original;r.selectNodeContents(formula);getSelection().removeAllRanges();getSelection().addRange(r);toast('已选中原式，可按 Ctrl+C 复制。')}}));
  const marked=book.markedQuestions.includes(q.id);
  const mark=button(marked?'已标记':'标记此题',()=>{
    book.markedQuestions=marked?book.markedQuestions.filter(id=>id!==q.id):[q.id,...book.markedQuestions];
    renderTarget();if(activeSheet==='library-dialog')renderIndex();queueSave();
  });
  mark.setAttribute('aria-pressed',String(marked));actions.append(mark);
  if(q.kind==='t:='||math.length>100||math.includes('\n')){
    const full=button('读完整题面',()=>{
      append(clear('full-statement'),make('h3',qTitle(q)),make('p',purposes[q.sourceLine],'progress-intro'),
        make('pre',statement,'example'),button('分步提示',showHints));
      showSheet('statement-sheet');
    },'anchor-btn');
    top.append(full);formula.classList.add('long-formula');formula.tabIndex=0;
  }
  const purpose=purposes[q.sourceLine];
  const reward=proofRewardLabel(q);
  const display=notation(q);
  append(root,top,display?make('span',display,'notation'):null,formula,purpose?make('p',purpose,'target-purpose'):null,
    ...unlockNotes(q,true),reward?make('small','证明奖励 · '+reward,'economy-note'):null,
    notice?make('p',notice,'economy-note'):null,actions,
    feedback?make('p',feedback,'feedback'):null);
  const namedInputs=library.namedInputs.get(q.id);
  if(namedInputs){
    const prior=make('div',null,'target-actions');prior.append(make('small','本题用到你在类型层写的定义'));
    for(const source of namedInputs)prior.append(button(source.name.slice(2)+' · 查看定义题',()=>chooseFromIndex(source),'anchor-btn'));
    root.append(prior);
  }
  for(const group of nativeRewardGroups.filter(g=>g.lines.includes(q.sourceLine))){
    const details=make('details',null,'income-options');
    details.append(make('summary',groupRewardLabel(group,true)));
    for(const line of group.lines)details.append(proofLink(line));
    root.append(details);
  }
  if(toll&&!missing&&engineStatus.amount<toll.cost)append(root,incomeOptions(toll.cost-engineStatus.amount,q.section));
  if(recentTools.length)root.append(button('新学 · '+recentTools.map(t=>t.name).slice(0,2).join('、'),()=>openTools('',recentTools.map(t=>t.id)),'recent-link'));
  if(hasPassed(q)){
    const peers=unitsFor(library.sectionMap.get(q.section)).flatMap(g=>g.questions);
    const index=peers.indexOf(q);
    const remaining=[...peers.slice(index+1),...peers.slice(0,index)].filter(other=>!hasPassed(other));
    const next=remaining.find(other=>!other.challenge)||remaining[0];
    if(next)actions.append(button(next.challenge?'查看下一道探索题':'下一道未通过题',()=>selectQuestion(next.id,true)));
  }
  renderHints();
}
function goToQuestion(q){
  focusDesk(false);mobilePane(false);
  if(onlyMissing&&hasPassed(q))onlyMissing=false;
  readSection(q.section);
  const row=$('page').querySelector('.question-row.selected');
  row?.scrollIntoView({block:'center'});row?.focus({preventScroll:true});
}
const theoremCards=[...metatheorems,...mathReference,...fsReference,...extraReference,...strategyReference,...terminology];
const assistantCards=[...mathReference.filter(card=>card.category==='assistant'),...strategyReference];
const referenceCards={
  all:theoremCards,
  assistant:assistantCards,
  types:[...mathReference.filter(card=>card.category==='types'),...extraReference,...assistantCards,...terminology.filter(card=>card.category==='types')],
  rules:[...mathReference.filter(card=>card.category==='rules'),...fsReference.filter(card=>!packById.has(card.id))],
  meta:metatheorems,
  packs:fsReference.filter(card=>packById.has(card.id)),
  terms:terminology
};
function cardAvailable(card,status){
  if(metatheorems.includes(card))return status.metarules?.includes(card.id)||status.mode==='creative';
  return !card.unlock||status.mode==='creative'||[card.unlock,...(card.alsoUnlocksWith||[])].some(id=>status.tools?.includes(id));
}
function introduce(added,status){
  const newlyOwned=new Set(added.map(t=>t.id));
  const fresh=theoremCards.filter(c=>{
    if(book.disclosures['introduced/'+c.id])return false;
    if(metatheorems.includes(c)){
      return status?.metarules?.includes(c.id)&&
        [c.unlock,...(c.alsoUnlocksWith||[])].some(reward=>newlyOwned.has(reward));
    }
    return c.unlock&&[c.unlock,...(c.alsoUnlocksWith||[])].some(id=>newlyOwned.has(id));
  });
  if(status)engineStatus=status;
  // A purchase can include earlier metarules. Open the example for the tool
  // the reader chose first, even if a prerequisite has an earlier card.
  fresh.sort((a,b)=>Number(newlyOwned.has(b.unlock))-Number(newlyOwned.has(a.unlock)));
  recentTools=fresh;
  const pack=theoremPacks.find(p=>newlyOwned.has(p.id)&&!book.disclosures['introduced/pack/'+p.id]);
  if(!fresh.length&&!pack)return;
  for(const card of fresh)book.disclosures['introduced/'+card.id]=true;
  if(pack){book.disclosures['introduced/pack/'+pack.id]=true;openPacks(pack.id,true)}
  else openTools('',fresh.map(c=>c.id));
  queueSave();return true;
}
function renderTools(){
  const host=clear('tool-results'),query=$('tool-search').value.trim().toLowerCase();
  const cards=referenceCards[referenceCategory];
  for(const filter of $('tool-categories').children)filter.setAttribute('aria-pressed',String(filter.dataset.category===referenceCategory));
  if(referenceIds.length&&!query){
    host.append(make('p','新解锁的数学工具','toc-title'),button('查看全部条目',()=>selectReferenceCategory('all')));
  }
  let matches=0;
  const matchesName=c=>[c.id,c.name,...(metatheorems.includes(c)?['m'+c.id]:[]),...c.aliases].some(k=>k.toLowerCase()===query);
  const exact=query&&(cards.find(c=>c.term&&matchesName(c))||cards.find(c=>c.id.toLowerCase()===query)||cards.find(matchesName));
  if(exact?.prefix||(!query&&(referenceCategory==='meta'||metatheorems.some(c=>c.prefix&&referenceIds.includes(c.id))))){
    host.append(make('p',prefixHelp,'prefix-help'));
  }
  const ordered=exact?[exact,...cards.filter(c=>c!==exact)]:cards;
  for(const card of ordered){
    if(!query&&referenceIds.length&&!referenceIds.includes(card.id))continue;
    const pack=packById.get(card.id);
    const searchable=[card.name,card.id,card.unlock,...(metatheorems.includes(card)?['m'+card.id,'元规则 元定理']:[]),card.prefix&&'规则名前缀 '+card.prefix,...card.aliases,card.when,card.example,card.pitfall,
      ...(pack?[...packTerms(pack),pack.purpose,qTitle(byLine.get(pack.line)),'定理包 大礼包']:[])].join(' ').toLowerCase();
    if(query&&!searchable.includes(query))continue;
    const d=make('details',null,'ref-card');
    d.dataset.card=card.id;
    const badge=pack?packState(pack):engineStatus.restrictedTools?.includes(card.unlock)?'本题受限':cardAvailable(card,engineStatus)?'可用':'可预读';
    const identifier=metatheorems.includes(card)?'m'+card.id:card.id;
    const shortcut=card.prefix?' · 前缀 '+card.prefix:'';
    const heading=card.term?card.name:(pack?.title||card.name)+' · '+identifier+shortcut+'　'+badge;
    append(d,make('summary',heading),make('p',card.when),make(card.term?'p':'pre',card.example,'example'),make('p',card.pitfall,'pitfall'));
    if(pack)d.append(make('small',packRequirement(pack),'pack-condition'),button('查看包内规则与取得条件',()=>openPacks(pack.id),'route-link'));
    else if(card.unlock&&!cardAvailable(card,engineStatus))d.append(button('查看解锁条件',()=>openUnlocks({tool:card.unlock}),'anchor-btn'));
    d.open=exact===card||(!query&&referenceIds[0]===card.id);
    host.append(d);matches++;
  }
  if(!referenceIds.length||query){
    for(const section of sections){
      const typeSection=ttSections.includes(section);
      for(const item of section.tools){
        if(['录制宏','类型断言'].includes(item.name))continue;
        const categories=item.referenceCategory?.split(' ')??(typeSection?[]:['rules']);
        if(referenceCategory!=='all'&&!(typeSection&&referenceCategory==='types')&&!categories.includes(referenceCategory))continue;
        if(query&&![section.title,item.name,item.text,item.example].join(' ').toLowerCase().includes(query))continue;
        const d=make('details',null,'ref-card');
        append(d,make('summary',item.name+' · '+section.title),make('p',item.text),item.example?make('pre',item.example,'example'):null,
          button('读这一节',()=>openSectionFromIndex(section),'anchor-btn'));
        host.append(d);matches++;
      }
    }
  }
  $('tool-count').textContent='共 '+matches+' 条';
  if(!matches){
    host.append(make('p','没有找到匹配的条目。'));
    if(query&&referenceCategory!=='all')host.append(button('在全部分类中搜索',()=>selectReferenceCategory('all'),'anchor-btn'));
  }
}
function selectReferenceCategory(category){
  referenceCategory=category;referenceIds=[];renderTools();
}
function openTools(query='',ids=[],category=ids.length||query?'all':referenceCategory){
  if(!library)return;
  referenceCategory=category;referenceIds=ids;$('tool-search').value=query;renderTools();showSheet('tools-dialog');
}
async function check(){
  const q=current();
  const previous=engineStatus;
  feedback=q.kind==='t:='?'正在检查定义…':'正在验证证明…';renderTarget();
  const ok=await rpc('check',{id:q.id,explain:true});
  if(ok===true||ok?.passed===true){
    engineStatus=await rpc('status');
    const before=new Set(sections.filter(isOpen).map(s=>s.id));
    if(!book.passed.includes(q.id))book.passed.push(q.id);
    const unlocked=sections.filter(s=>isOpen(s)&&!before.has(s.id));
    const earned=engineStatus.amount-previous.amount;
    feedback=(q.kind==='t:='?'定义已通过本题的计算检查。':'证明已验证。')+(earned>0?'推理素 +'+mass(earned)+'，已到账。':'')+achievementNotice(previous,engineStatus)+(unlocked.length?'已解锁 '+unlocked.map(s=>s.title).join('、')+'。':'');
    toast(feedback);engineDirty=true;queueSave();renderPage(true);if(activeSheet==='library-dialog')renderIndex();
  }else feedback=ok?.reason||{p:'尚未找到此次目标的无假设推导。检查定理表中的结论及假设行。',d:'尚未找到结论和条件都匹配的自录规则。检查前提次序，并把推演录成宏。',t:'暂未找到具有该类型的完整证据。检查类型、尚未解决的目标及依赖行。','t:=':'定义尚未通过本题的计算检查。核对定义名称、输入顺序与边界例子。'}[q.kind];
  renderTarget();
}
async function presentLayer(layer){
  if(!['fs','tt','progress'].includes(layer))layer='fs';
  book.layer=layer;
  document.querySelectorAll('[data-layer]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.layer===layer)));
  const progress=layer==='progress';
  if(progress){
    if(activeSheet==='hint-sheet')closeSheet(false);
    hintsState(current()).open=false;
  }
  $('target').hidden=progress;$('engine-host').hidden=progress;$('progress').hidden=!progress;
  renderHints();if(progress){await rpc('layer',{layer:'fs'});engineStatus=await rpc('status');renderProgress()}else await rpc('layer',{layer});queueSave();
}
function renderProgress(){
  const host=clear('progress'),done=new Set([...book.passed,...book.historical].filter(id=>library.byId.has(id)));
  const earned=new Set(engineStatus.achievements||[]);
  const chapterPanel=make('section'),achievementPanel=make('section'),nav=make('nav',null,'progress-tabs');
  chapterPanel.id='chapter-progress';achievementPanel.id='achievement-progress';
  nav.setAttribute('aria-label','进度视图');
  const chapterTab=button('章节进度',()=>show(false));
  const achievementTab=button('成就',()=>show(true));
  chapterTab.setAttribute('aria-controls',chapterPanel.id);
  achievementTab.setAttribute('aria-controls',achievementPanel.id);
  achievementTab.hidden=engineStatus.mode==='creative';
  function show(achievements,remember=true){
    chapterPanel.hidden=achievements;achievementPanel.hidden=!achievements;
    chapterTab.setAttribute('aria-pressed',String(!achievements));
    achievementTab.setAttribute('aria-pressed',String(achievements));
    if(remember){book.disclosures['progress/achievements']=achievements;queueSave()}
  }
  append(host,append(nav,chapterTab,achievementTab),chapterPanel,achievementPanel);
  show(!achievementTab.hidden&&book.disclosures['progress/achievements']===true,false);
  const wall=achievementRows.flat(),earnedCount=wall.filter(name=>earned.has(name)).length;
  append(achievementPanel,make('h3','成就墙 · 已获得 '+earnedCount+' / '+wall.length),
    make('p','取得一项成就，就能看见同一排还有哪些成就。','progress-intro'));
  const rows=make('div',null,'achievement-wall');
  achievementRows.forEach((row,index)=>{
    const revealed=index===0||row.some(name=>earned.has(name));
    const group=make('ul',null,'achievement-row');
    group.setAttribute('aria-label','第 '+(index+1)+' 排');
    for(const name of row){
      const state=earned.has(name)?'earned':revealed?'available':'hidden';
      const cell=make('li',null,'achievement-cell');cell.dataset.state=state;
      const stateText=make('span',state==='earned'?'已获得':revealed?'未获得':'尚未揭晓','achievement-state');
      append(group,append(cell,stateText,document.createTextNode(revealed?name:'?')));
    }
    rows.append(group);
  });
  achievementPanel.append(rows);
  const extras=unlistedAchievements.filter(name=>earned.has(name));
  if(extras.length)achievementPanel.append(make('p','其他已获成就 · '+extras.join('、'),'progress-intro'));
  const metrics=make('div',null,'metrics');
  for(const [n,title,tone] of [[done.size,'已通过','done'],[library.byId.size-done.size,'未通过','pending'],[sections.filter(isOpen).length+' / '+sections.length,'已开放小节','active']]){
    const tile=make('div');
    tile.dataset.tone=tone;
    metrics.append(append(tile,make('strong',n),make('small',title)));
  }
  chapterPanel.append(metrics);
  const imported=[...done].filter(id=>!book.passed.includes(id)).length;
  if(imported)chapterPanel.append(make('p','已通过的题目中，有 '+imported+' 题沿用存档中的通过记录。','progress-intro'));
  if(current()){
    const q=current(),unit=library.sectionMap.get(q.section);
    const continuation=make('div',null,'continuation');
    append(continuation,make('small','可从这里继续'),make('h3',unit.title),make('p',qTitle(q)),button('进入这道练习',()=>selectQuestion(q.id,true),'primary'));
    chapterPanel.append(continuation);
  }
  for(const chapter of chapters){
    const units=library.byChapter.get(chapter.id);
    const questions=units.flatMap(s=>library.bySection.get(s.id));
    const gates=questions.filter(isKeyQuestion);
    const passedGates=gates.filter(q=>done.has(q.id)).length;
    const remaining=questions.filter(q=>!done.has(q.id));
    const passedQuestions=questions.length-remaining.length;
    const explorations=remaining.filter(q=>q.challenge).length;
    const row=make('div',null,'progress-line'),bar=make('progress');
    row.dataset.chapter=chapter.id;
    bar.max=questions.length;bar.value=passedQuestions;
    row.dataset.stage=remaining.length===0?'complete':passedQuestions?'partial':'empty';
    bar.setAttribute('aria-label',chapter.title+'全部题目');
    const figures=make('div',null,'chapter-counts');
    const pending=pendingButton(remaining.length,()=>openIndex('pending',chapter.id));
    const exploreLabel='其中探索题 '+explorations;
    append(figures,make('span','已通过 '+passedQuestions+' / '+questions.length,'chapter-passed'),pending,
      explorations?button(exploreLabel,()=>openIndex('pending',chapter.id,'explore'),'explore-count'):make('span',exploreLabel,'explore-count'));
    append(row,make('strong',chapter.label+'　'+chapter.title),make('span','关键题 '+passedGates+' / '+gates.length),bar,figures);
    chapterPanel.append(row);
  }
  append(chapterPanel,button('查看全书未通过题',()=>openIndex('pending')),button('定理与术语速查',()=>openTools()),button('已取得定理包 '+theoremPacks.filter(packOwned).length+' / '+theoremPacks.length,()=>openPacks()),button('存档与恢复',()=>showDialog('save-dialog')));
}
function openIndex(filter,scope=null,kind='all'){
  if(!library)return;
  if(filter==='pending')pendingKind=kind;
  if(filter){currentFilter=filter;indexScope=scope;$('search').value='';searchLimit=40}
  chapterFolders.add(sec().chapter);sectionFolders.add(sec().id);
  renderIndex();showSheet('library-dialog');
}
function setFilter(f){currentFilter=f;indexScope=null;searchLimit=40;renderIndex()}
function chooseFromIndex(q){if(!isOpen(library.sectionMap.get(q.section)))return blocked(library.sectionMap.get(q.section));closeSheet(false);selectQuestion(q.id,true).then(()=>goToQuestionIfDesktop(q))}
async function openQuestionHints(q){
  const s=library.sectionMap.get(q.section);
  if(!isOpen(s))return blocked(s);
  closeSheet(false);
  await selectQuestion(q.id,true);
  if(current()?.id!==q.id)return;
  showSheet('hint-sheet');
}
function goToQuestionIfDesktop(q){
  if(smallScreen.matches||activeSheet)return;
  if(book.question===q.id)$('page').querySelector('.question-row.selected')?.scrollIntoView({block:'center'});
}
function openSectionFromIndex(s,group){
  if(!isOpen(s))return blocked(s);
  closeSheet(false);readSection(s.id);
  if(group){
    if(onlyMissing){onlyMissing=false;renderPage(true)}
    const anchor=$(group);anchor?.scrollIntoView({block:'start'});anchor?.focus({preventScroll:true});
  }
}
function treeBranch(title,id,opened,totals,locked=false){
  const details=make('details',null,'tree-branch');details.open=opened.has(id);
  const heading=make('summary');
  heading.append(make('span',title,'branch-title'),' ',progressTally(totals));
  if(locked)heading.append(' ',make('small','待解锁','branch-lock'));
  details.append(heading);
  details.ontoggle=()=>{if(details.isConnected){if(details.open)opened.add(id);else opened.delete(id)}};
  return details;
}
function renderIndex(){
  const root=clear('index-results'),term=$('search').value.trim().toLowerCase();
  document.querySelectorAll('[data-filter]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.filter===currentFilter)));
  if(currentFilter==='recent'||currentFilter==='saved'){
    const ids=currentFilter==='recent'?book.recentQuestions:book.markedQuestions;
    for(const id of ids){
      const q=library.byId.get(id);
      if(q&&(!term||[qTitle(q),q.target,...packsFor(q).flatMap(packTerms),purposes[q.sourceLine]].join(' ').toLowerCase().includes(term)))
        root.append(questionRow(q,()=>chooseFromIndex(q)));
    }
    if(currentFilter==='recent'){
      if(!root.childNodes.length)root.append(make('p','这里按进入练习的时间排列，最近的一题在最前面。'));
      return;
    }
  }
  if(!term&&(currentFilter==='toc'||currentFilter==='saved')){
    for(const ch of chapters){
      const items=library.byChapter.get(ch.id).filter(s=>currentFilter!=='saved'||book.bookmarks.includes(s.id));if(!items.length)continue;
      const total=counts(items.flatMap(s=>library.bySection.get(s.id)));
      const chapter=treeBranch(ch.label+'　'+ch.title,ch.id,chapterFolders,total);
      for(const s of items){
        const qs=library.bySection.get(s.id),status=counts(qs);
        const entry=treeBranch(s.title,s.id,sectionFolders,status,!isOpen(s));
        entry.append(button(isOpen(s)?'从节首阅读':'查看解锁条件',()=>openSectionFromIndex(s),'anchor-btn'));
        for(const g of unitsFor(s)){
          const row=button('',()=>openSectionFromIndex(s,g.id),'toc-entry');
          append(row,make('span',g.title),progressTally(counts(g.questions)));
          entry.append(row);
        }
        chapter.append(entry);
      }
      root.append(chapter);
    }
    if(!root.childNodes.length)root.append(make('p','在证明台标记一道题，或用书页右上角的星号收藏一节，就能从这里回来。'));return;
  }
  const hintIndex=currentFilter==='hints';
  if(currentFilter==='pending'){
    const options=make('div',null,'filters pending-kinds');
    options.setAttribute('role','group');options.setAttribute('aria-label','未通过的题目类型');
    for(const [kind,label] of [['all','全部'],['regular','常规题'],['explore','探索题']]){
      const toggle=button(label,()=>{pendingKind=kind;searchLimit=40;renderIndex();root.querySelector('[data-kind="'+kind+'"]').focus()});
      toggle.dataset.kind=kind;toggle.setAttribute('aria-pressed',String(pendingKind===kind));options.append(toggle);
    }
    root.append(options);
  }
  if(hintIndex)root.append(make('p','可以搜题名，也可以搜设问里的词。点开先看设问，需要具体做法时再选讲解。','progress-intro'));
  if(indexScope)root.append(button((chapters.find(c=>c.id===indexScope)?.title||'本章')+'　× 移除范围',()=>{indexScope=null;renderIndex()},'anchor-btn'));
  let matches=0;for(const s of sections){
    if(indexScope&&s.chapter!==indexScope)continue;
    if(currentFilter==='open'&&!isOpen(s)||currentFilter==='saved'&&!book.bookmarks.includes(s.id))continue;
    let firstMatch=true;
    for(const q of library.bySection.get(s.id)){
      if(currentFilter==='pending'&&(hasPassed(q)||pendingKind==='regular'&&q.challenge||pendingKind==='explore'&&!q.challenge))continue;
      const levels=hintIndex?hintStepsFor(q):[];
      const gates=hintIndex?hintTollsFor(q):[];
      const prompt=hintIndex?reflectionQuestions[q.sourceLine]:'';
      const showSteps=hintIndex&&!q.challenge&&hintAccess(q);
      const read=engineStatus.mode==='creative'?levels.length:engineStatus.hintLevels?.[q.id]||0;
      const localSteps=[...(showSteps?q.steps.map(step=>step.title):[]),
        ...levels.map((level,i)=>(i<read?level.title:level.preview||level.title)+' · '+(i<read?'已开放':mass(level.cost))),
        ...gates.map(gate=>gate.title+' · '+(tollDue(gate)?mass(gate.cost):'已开放'))];
      const boughtText=term?levels.slice(0,read).flatMap(level=>level.paragraphs??level.text??[]):[];
      if(term&&![s.title,qTitle(q),q.target,q.name||'',...packsFor(q).flatMap(packTerms),purposes[q.sourceLine],prompt,...(s.tools||[]).map(t=>t.name),...localSteps,...boughtText,...(showSteps?q.steps.flatMap(step=>[step.hint,step.detail]):[])].join(' ').toLowerCase().includes(term))continue;
      if(++matches>searchLimit)continue;
      if(hintIndex&&firstMatch){root.append(make('div',s.title,'toc-title'));firstMatch=false}
      const row=questionRow(q,()=>hintIndex?openQuestionHints(q):chooseFromIndex(q));
      if(hintIndex){
        row.classList.add('hint-index-row');
        row.append(make('span',prompt,'index-question'));
        if(localSteps.length)row.append(make('small',localSteps.join('　·　'),'index-steps'));
      }
      root.append(row);
    }
  }
  if(!matches)root.append(make('p','没有符合条件的题目。'));
  if(matches>searchLimit)root.append(button('继续显示（共 '+matches+' 题）',()=>{searchLimit+=40;renderIndex()}));
}
function cleanBook(raw){
  if(!raw||typeof raw!=='object')throw Error('缺少教材记录');
  const result=newBook();
  for(const key of ['passed','historical','legacyTools','opened','bookmarks']){
    if(!Array.isArray(raw[key])||!raw[key].every(x=>typeof x==='string'))throw Error('无效的进度字段 '+key);
    result[key]=[...new Set(raw[key])];
  }
  if(Number.isFinite(raw.readerWidth))result.readerWidth=raw.readerWidth;
  for(const key of ['markedQuestions','recentQuestions']){
    if(Array.isArray(raw[key]))result[key]=[...new Set(raw[key].filter(x=>typeof x==='string'))];
  }
  for(const key of ['positions','hints','notes','drafts','disclosures']){if(raw[key]&&typeof raw[key]==='object'&&!Array.isArray(raw[key]))result[key]=raw[key]}
  for(const [id,h] of Object.entries(result.hints)){if(!h||!Array.isArray(h.steps)||!Array.isArray(h.details))throw Error('无效的提示记录 '+id)}
  library.retainPreviousAccess(result,raw.routeRevision);
  result.section=raw.section;result.question=raw.question;result.layer=raw.layer;result.preview=raw.preview===true;return result;
}
function restoreLocation(){
  let q=library.byId.get(book.question)||library.byId.get('aa')||library.byId.values().next().value;
  if(!isOpen(library.sectionMap.get(q.section)))q=library.byId.get('aa');
  book.question=q.id;
  if(!library.sectionMap.has(book.section)||!isOpen(sec()))book.section=q.section;
  if(!['progress','fs','tt'].includes(book.layer))book.layer=q.kind.startsWith('t')?'tt':'fs';
}
let importVersion=0;
function clearImport(){
  staged=null;clear('import-preview').hidden=true;$('save-result').textContent='';
  return ++importVersion;
}
function stageImport(text,name){
  clearImport();
  try{
    text=text.replace(/^\uFEFF/,'');if(!text.trim())throw Error('存档内容为空');
    let data=null;
    if(text.trimStart().startsWith('{')){
      try{data=JSON.parse(text)}catch{ /* 原版打乱的文本也可能以左花括号开头。 */ }
      if(data){if(data.format!=='deductrium-guided'||data.version!==1||!data.engine)throw Error('无法识别这份工作区备份的格式');data.book=cleanBook(data.book)}
    }
    staged={text,data};
    const preview=clear('import-preview');preview.hidden=false;
    append(preview,make('p',(name||'粘贴文本')+' · '+(data?'完整备份':'Deductrium 存档')+'。载入后将替换当前本机进度。'),button('确认载入',()=>busy(importStaged),'primary'));
    $('save-result').textContent='';
  }catch(e){staged=null;$('import-preview').hidden=true;$('save-result').textContent=e.message}
}
async function importStaged(){
  const candidate=staged;
  if(!candidate)return;
  if(!await save()){$('save-result').textContent='未载入。请先导出当前进度，再刷新页面。';return}
  if(candidate!==staged)return;
  const {data,text}=candidate, next=data?data.book:newBook();
  $('save-result').textContent='正在校验和恢复存档…';
  let status;
  try{status=data?await rpc('restore',{state:data.engine}):await rpc('import',{code:text})}
  catch(e){$('save-result').textContent='未载入。'+e.message;return}
  if(!data){next.historical=(status.passed||[]).filter(id=>library.byId.has(id));next.passed=(status.verified||[]).filter(id=>library.byId.has(id));next.legacyTools=status.tools||[];library.recover(next);
    if(status.mode==='creative')next.opened=sections.map(s=>s.id);
    const resume=library.resumeAfterImport(next);
    next.section=resume.section;next.question=resume.id;
    next.layer='progress';next.preview=true;
  }
  if(activeSheet)closeSheet(false);
  clearGuideLink();
  book=next;recentTools=[];onlyMissing=false;indexScope=null;restoreLocation();feedback='存档已载入。';workState=await rpc('snapshot');
  applyReaderWidth(book.readerWidth);
  engineStatus=await rpc('select',{id:book.question,preview:true});await presentLayer(book.layer);renderPage();renderTarget();$('book').scrollTop=book.positions[book.section]||0;
  if(hintsState(current()).open)showSheet('hint-sheet');
  staged=null;$('import-preview').hidden=true;$('import-file').value='';$('import-text').value='';
  $('save-dialog').close();toast('存档已载入。');engineDirty=true;queueSave();
}
async function download(full){
  notePosition();
  const {text,note}=full?{text:JSON.stringify(backup(await rpc('snapshot')))}:await rpc('exportDetails');
  const blob=new Blob([text],{type:full?'application/json;charset=utf-8':'text/plain;charset=utf-8'});
  const url=URL.createObjectURL(blob),a=make('a');a.href=url;a.download='deductrium-'+(full?'guided-':'original-')+new Date().toISOString().slice(0,10)+(full?'.json':'.txt');
  document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),30000);$('save-result').textContent='已生成下载文件。'+(note||'');
}
async function init(){
  const [response,awards]=await Promise.all([fetch('data/catalog.json'),fetch('data/rewards.json')]);if(!response.ok||!awards.ok)throw Error('题库读取失败');
  library=buildLibrary(await response.json(),sections,fsLesson,ttLesson);
  requiredSources=courseRequirements([...library.byId.values()].filter(q=>!q.challenge).flatMap(requiredProofTools),tolls).proofs;
  for(const q of library.byId.values())byLine.set(q.sourceLine,q);
  for(const q of byLine.values())for(const id of requiredProofTools(q)){
    if(!usesByTool.has(id))usesByTool.set(id,[]);
    usesByTool.get(id).push(q.sourceLine);
  }
  for(const r of await awards.json()){
    const label=r.title.replace(/^解锁\s*/,'').split(/\s+(?:提示|即|可|它|建议|例如|并拆除|将|后方)|[，。]/)[0];
    if(r.name&&label.length<28&&!/地图|闸门|#|拆门|门后|刚才|这个定义|斜对面/.test(label))rewardNames.set(r.name,label);
  }
  let saved;try{saved=await loadBook()}catch(e){toast('无法打开本地进度库，可用文件备份。')}
  if(saved){book=cleanBook(saved.book);workState=saved.engine}
  applyReaderWidth(book.readerWidth);
  // Restore the actual balance, purchased gates and tools before building
  // any exercise actions. A paid exercise can be the first page on reload.
  restoreLocation();
  $('engine').src='workbench.html';await waitReady;
  if(workState)await rpc('restore',{state:workState});
  engineStatus=await rpc('select',{id:book.question,preview:!!workState});active=true;await presentLayer(book.layer);
  renderPage();renderTarget();$('book').scrollTop=book.positions[book.section]||0;
  if(!workState)introduce(engineStatus.newTools||[],engineStatus);
  if(workState&&hintsState(current()).open&&book.layer!=='progress')showSheet('hint-sheet');
  engineDirty=true;queueSave();
  async function followGuide(){
    const line=/^#q-(\d+)$/.exec(location.hash);
    const q=line&&byLine.get(Number(line[1]));
    if(q)await selectQuestion(q.id,true);
  }
  window.addEventListener('hashchange',followGuide);
  window.addEventListener('message',event=>{
    if(event.origin!==location.origin||event.data?.source!=='deductrium-guide'||event.source?.opener!==window)return;
    const line=event.data.line;if(!byLine.has(line))return;
    const hash='#q-'+line;
    if(location.hash!==hash)location.hash=hash;else followGuide();
  });
  await followGuide();
}
$('open-index').onclick=$('chapter-link').onclick=()=>activeSheet==='library-dialog'?closeSheet():openIndex();
$('see-packs').onclick=()=>openPacks();
$('see-unlocks').onclick=()=>openUnlocks();
$('wallet').onclick=()=>{if(library)openUnlocks(null,'costs')};
for(const ch of chapters)$('route-chapter').add(new Option(ch.label+' · '+ch.title,ch.id));
for(const [key,title] of Object.entries(constructionKinds))$('route-kind').add(new Option(title,key));
$('route-kind').onchange=renderUnlocks;
for(const tab of $('route-tabs').querySelectorAll('button'))tab.onclick=()=>openUnlocks(null,tab.dataset.mode);
$('route-chapter').onchange=()=>{routeScope=null;renderUnlocks()};
$('unlock-search').oninput=renderUnlocks;
$('focus-desk').onclick=()=>{if(activeSheet)closeSheet(false);focusDesk(!document.body.classList.contains('focus-desk'))};
const splitter=$('splitter');
splitter.onpointerdown=e=>{
  if(e.button!==0)return;
  splitter.setPointerCapture(e.pointerId);document.body.classList.add('resizing');
};
splitter.onpointermove=e=>{
  if(splitter.hasPointerCapture(e.pointerId))applyReaderWidth(100*e.clientX/innerWidth);
};
splitter.onlostpointercapture=()=>{document.body.classList.remove('resizing');queueSave()};
splitter.ondblclick=()=>{applyReaderWidth(null);queueSave()};
splitter.onkeydown=e=>{
  if(!['ArrowLeft','ArrowRight','Home'].includes(e.key))return;
  e.preventDefault();
  applyReaderWidth(e.key==='Home'?null:(book.readerWidth??33)+(e.key==='ArrowLeft'?-2:2));queueSave();
};
$('mobile-pane').onclick=()=>mobilePane(!document.body.classList.contains('mobile-desk'));
document.querySelectorAll('.side-sheet .close').forEach(b=>b.onclick=()=>closeSheet());
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'&&activeSheet&&!$('save-dialog').open){e.preventDefault();closeSheet()}
});
$('open-save').onclick=()=>showDialog('save-dialog');
document.querySelectorAll('dialog .close').forEach(b=>b.onclick=()=>b.closest('dialog').close());
document.querySelectorAll('dialog').forEach(d=>d.addEventListener('click',e=>{if(e.target===d){const r=d.getBoundingClientRect();if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)d.close()}}));
$('bookmark').onclick=()=>{const id=book.section;if(book.bookmarks.includes(id))book.bookmarks=book.bookmarks.filter(x=>x!==id);else book.bookmarks.push(id);renderPage(true);queueSave()};
document.querySelectorAll('[data-layer]').forEach(b=>b.onclick=()=>busy(()=>{clearGuideLink();return presentLayer(b.dataset.layer)}));
document.querySelectorAll('[data-filter]').forEach(b=>b.onclick=()=>setFilter(b.dataset.filter));
$('search').oninput=()=>{searchLimit=40;renderIndex()};
$('tool-search').oninput=renderTools;
for(const filter of $('tool-categories').children)filter.onclick=()=>selectReferenceCategory(filter.dataset.category);
$('book').addEventListener('scroll',()=>{if(active){notePosition();queueSave()}},{passive:true});
$('import-file').onchange=async e=>{
  const file=e.target.files[0],version=clearImport();
  if(!file)return;
  e.target.value='';
  try{
    const text=await file.text();
    if(version===importVersion)stageImport(text,file.name);
  }catch{if(version===importVersion)$('save-result').textContent='文件读取失败，请重新选择存档。'}
};
$('import-text').oninput=clearImport;
$('save-dialog').addEventListener('close',clearImport);
$('import-paste').onclick=()=>stageImport($('import-text').value);
$('export-full').onclick=()=>busy(()=>download(true));$('export-old').onclick=()=>busy(()=>download(false));
init().catch(e=>{const page=clear('page');append(page,make('h1','未能打开研习手册'),make('p',e.message),make('p','请使用项目的启动脚本打开本地网页。'));console.error(e)});
