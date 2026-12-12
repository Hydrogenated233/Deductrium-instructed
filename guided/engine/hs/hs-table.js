// The book, rule shelf and proof checker share this single HSLayer.
import {BookHSLayer} from './hs-notebook.js';
import {bookProofTargets} from './hs-book-targets.js';
import {roomRules} from './hs-experiments.js';
import {courseDefinitionRules} from './hs-course-definitions.js';
import {HilbertSystem} from '../v2/hs/core/core.js';
import {HSParser} from '../v2/hs/core/parser.js';
import {initialSurvivalRules,initialCreativeRules} from '../v2/hs/core/initial.js';
import {getSurvivalRules} from '../v2/hs/rewards.js';
import {SurvivalAccess} from '../v2/hs/access.js';
import {LangMgr} from '../v2/lang.js';
import {prepareDefinitions} from './hs-definitions.js';
import {createClassicMigration} from './hs-import-classic.js';
import {attachRuleShelf} from './hs-rule-shelf.js';

const targets=fetch(new URL('../../data/hs-targets-v2.json',import.meta.url)).then(r=>r.json()).then(bookProofTargets);
new LangMgr('zh');
const newSheetId=()=>Array.from(crypto.getRandomValues(new Uint32Array(4)),n=>n.toString(16).padStart(8,'0')).join('');

function showArchive(record){
  const panel=document.createElement('details'),heading=document.createElement('summary'),why=document.createElement('p'),steps=document.createElement('ol');
  panel.className='proof-archive';
  heading.textContent='查看存档中的 '+record.rows+' 行推导';
  why.textContent=record.reason;
  for(const row of record.archive){
    const li=document.createElement('li'),formula=document.createElement('code');
    formula.textContent=row.formula;
    li.append(formula,'　'+(row.rule||'假设')+(row.premises.length?'，引用第 '+row.premises.join('、')+' 行':''));
    if(row.arguments.length)li.append('　'+row.arguments.join('，'));
    steps.append(li);
  }
  panel.append(heading,why,steps);
  document.getElementById('propList').querySelector('header').after(panel);
}

window.openProofTable=async({creative,tools=[],notebook,onchange=()=>{},zone='',classic,classicFavorites,mergeClassic,question,onRuleUsed,legacyInput=''})=>{
  const formulae=await targets,hs=new BookHSLayer(),parser=new HSParser();
  const definitions=prepareDefinitions(classic);
  const builtins=[creative?initialCreativeRules:initialSurvivalRules,roomRules[zone],definitions.rules,
    courseDefinitionRules(id=>creative||tools.includes(id))].filter(Boolean).join('\n');
  if(notebook){
    const rewards=new Set(tools);
    hs.trustNotebookAxioms(builtins+'\n'+(creative?'':getSurvivalRules(rewards,new Map())),creative?null:new SurvivalAccess(rewards));
    hs.deserialize(notebook,builtins);
    const restored=hs.serialize().s.sheets;
    if(notebook.s.sheets.some((sheet,i)=>sheet.cmds&&!restored[i]?.cmds))throw Error('有一张证明表未能重放，原草稿已保留。');
  }else hs.addRules(builtins,{builtin:true});
  const applied=new Set(tools);
  if(creative){
    hs.unlockBasicPropCmd();hs.unlockBasicRuleCmd();
    for(const scope of ['c','v','f'])hs.unlockMetaBlock(scope);
  }else hs.configureSurvival(applied);

  const gui=hs.getSheetGui(),system=hs.hilbertSystem;
  const builtinsSeen=new Set(hs.serde.builtinInstances.values());
  // Earned packages can add proven builtins after the initial ruleset.
  const earnedNames=new Set(tools);
  if(!creative){
    const names=getSurvivalRules(earnedNames,new Map()).split('\n').map(line=>line.trim().split(':',1)[0]);
    for(const name of names){
      const instance=system.rules.get(system.renamedSysRule.get(name)||name);
      if(instance&&!notebook?.rbi?.some(([original,alias])=>alias===name&&original!==name))builtinsSeen.add(instance);
    }
  }
  const migration=classic&&createClassicMigration(classic,hs);
  const archives=[...(notebook?.archives||[])];
  const ids=new WeakMap();
  gui.sheets.forEach((sheet,i)=>ids.set(sheet,notebook?.sheetIds?.[i]||newSheetId()));
  const sheetId=sheet=>{if(!ids.has(sheet))ids.set(sheet,newSheetId());return ids.get(sheet)};
  function restoreLegacyDraft(q,input){
    const goal=q?.kind==='p'?formulae[q.sourceLine]:null;
    const result=migration.migrateCurrent(q?.title||'存档中的推导',goal?.includes('⊢')?goal:null);
    if(result.status==='preserved'){
      if(!archives.some(x=>JSON.stringify(x.archive)===JSON.stringify(result.archive))){
        archives.push(result);showArchive(result);
      }
    }
    hs.cmdInput.setValue(input||'');
    return result;
  }
  archives.forEach(showArchive);
  if(mergeClassic&&migration)restoreLegacyDraft(question,legacyInput);
  if(typeof notebook?.input==='string'&&(!mergeClassic||!legacyInput))hs.cmdInput.setValue(notebook.input);
  const applyLegacy=name=>{
    const alias=migration?.useRule(name);
    if(alias)return alias;
    const builtin=system.renamedSysRule.get(name)||name;
    if(system.rules.has(builtin))return builtin;
    throw Error('这条存档规则尚未能在当前证明中重放：'+name);
  };
  const shelf=attachRuleShelf(hs,{classic,creative,classicFavorites,applyLegacy,onRuleUsed,onchange,saved:notebook?.shelf});
  const refreshDefinitions=definitions.attach(hs,onchange);
  const transform=hs.cmdEngine.transformInput;
  const resolveName=name=>classic?.deductions.includes(name)&&!system.rules.has(name)?applyLegacy(name):name;
  hs.cmdEngine.transformInput=input=>transform(input.replace(/(^|[;\n])([ \t]*)(?:(d|entr|inln)([ \t]+))?([^\s;]+)/g,
    (whole,start,space,cmd,gap,name)=>start+space+(cmd?cmd+gap:'')+resolveName(name)));
  document.querySelector('#hs-cmd-input').addEventListener('input',onchange);
  hs.onchange=onchange;
  function pendingInput(){
    if(hs.navigator.active)return '';
    const {currentDef,currentArgTexts}=hs.cmdEngine,text=hs.cmdInput.getValue();
    return currentDef?[currentDef.name,...currentArgTexts,text].join(' '):text;
  }
  function captureDraft(){
    gui.saveCurrentSheet();
    const sheet=gui.sheets[gui.activeIndex];
    return {id:sheetId(sheet),name:sheet.name,pe:sheet.pe,cmds:system.genCmd(sheet.ctx.props).join(';'),input:pendingInput()};
  }
  function resumeDraft(draft){
    if(typeof draft?.cmds!=='string')throw Error('推理草稿无法读取。');
    const check=new HilbertSystem();
    check.rules=new Map(system.rules);check.renamedSysRule=new Map(system.renamedSysRule);
    const cmds=draft.cmds.split(';').filter(x=>x.trim()).map(cmd=>parser.parse(cmd,'cmd'));
    check.fromCmd(cmds);
    const context=check.saveContext();
    while(hs.navigator.active)hs.navigator.back();
    hs.cmdEngine.clearState();gui.saveCurrentSheet();
    let i=gui.sheets.findIndex(s=>sheetId(s)===draft.id);
    if(i<0){gui.addSheet(false);i=gui.activeIndex;gui.sheets[i].name=draft.name||gui.sheets[i].name;ids.set(gui.sheets[i],draft.id||newSheetId());}
    const sheet=gui.sheets[i];
    gui.activeIndex=i;sheet.ctx=context;sheet.pe=draft.pe||[];
    system.loadContext(context);gui.restoreExpanded(sheet.pe);gui.afterChange();
    hs.cmdInput.setValue(draft.input||'');onchange();
  }
  return {
    syncTools(names){
      let updated=false;
      if(!creative)for(const name of names)if(!applied.has(name)){
        const before=new Set(system.rules.values());
        applied.add(name);hs.applyReward(name);updated=true;
        const extra=courseDefinitionRules(id=>id===name).split('\n').filter(line=>line&&!system.rules.has(system.getSysRuleName(line.split(':',1)[0])));
        if(extra.length)hs.addRules(extra.join('\n'));
        for(const rule of system.rules.values())if(!before.has(rule))builtinsSeen.add(rule);
      }
      if(updated){shelf.refresh();refreshDefinitions();}
    },
    target(line){
      const text=formulae[line];
      hs.lastGateAST=text?parser.parse(text,text.includes('⊢')?'rule':'wff'):null;
      hs.refreshRewardUI();return text;
    },
    check(line){
      const text=formulae[line];if(!text)return false;
      return text.includes('⊢')?hs.checkRuleGate(parser.parse(text,'rule')):hs.checkPropGate(parser.parse(text,'wff'));
    },
    signature:()=>JSON.stringify([hs.serde.serializeSheets().sheets.map(s=>s.cmds),[...system.rules.values()].filter(d=>d.step?.length&&!builtinsSeen.has(d)).map(d=>d.toString())]),
    recordedRules:()=>[...system.rules].filter(([,d])=>d.step?.length&&!d.error&&!builtinsSeen.has(d)),
    legacyOrder:names=>shelf.legacyOrder(names),
    rows:()=>hs.navigator.rootContext?.props??system.props,
    captureDraft,resumeDraft,restoreLegacyDraft,
    fillLine(text){
      if(typeof text!=='string'||!text.trim())throw Error('请先选中示范里的一步。');
      if(hs.navigator.active)throw Error('先返回正在写的证明，再填入这一步。');
      const current=hs.cmdInput.getValue().trim();
      if(hs.cmdEngine.isExecuting())throw Error('输入栏正在等待参数。请先完成当前命令，或按 Esc 取消。');
      if(current&&current!==text.trim())throw Error('输入栏里还有草稿。请先执行或移走它，再填入示范。');
      hs.cmdInput.setValue(text);hs.cmdInput.focus();onchange();
    },
    save(){
      const book=hs.serialize(),input=pendingInput();
      if(input)book.input=input;
      book.shelf=shelf.save();book.sheetIds=gui.sheets.map(sheetId);
      if(archives.length)book.archives=archives;
      return book;
    },
    showRules:visible=>document.body.classList.toggle('rules-hidden',!visible),
  };
};
