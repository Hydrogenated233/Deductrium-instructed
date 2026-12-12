import assert from 'node:assert/strict';
import {readFile,readdir,mkdir,writeFile,rename,rm} from 'node:fs/promises';
import {HSLayer} from '../../guided/engine/v2/hs/main.js';
import {HilbertSystem} from '../../guided/engine/v2/hs/core/core.js';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';
import {SurvivalAccess} from '../../guided/engine/v2/hs/access.js';
import {getSurvivalRules} from '../../guided/engine/v2/hs/rewards.js';
import {initialCreativeRules,initialSurvivalRules} from '../../guided/engine/v2/hs/core/initial.js';
import {createClassicMigration} from '../../guided/engine/hs/hs-import-classic.js';
import {openLegacyWorkspace} from '../../guided/engine/legacy-workspace.js';
import {LegacyCodec} from '../../guided/engine/legacy-codec.js';
import {SavesParser} from '../../guided/engine/fs/savesparser.js';
import {lessonFor} from '../../guided/content/logic/fs.mjs';
import {explorationFor} from '../../guided/content/explorations.mjs';
import {walkthroughPacksFor} from '../../guided/content/logic/theorem-packs.mjs';
import {toolsFor} from '../fixtures/proof-fixture-tools.mjs';
import {proofUnlocks} from '../../guided/course/proof-unlocks.mjs';
import {fsPaidHints} from '../../guided/content/logic/fs-paid-hints.mjs';
import {recipes} from '../formal/formal-guide-recipes.mjs';
import {oldPlanner} from '../formal/formal-legacy-derivation.mjs';
import {derive} from '../formal/formal-worked-proofs.mjs';
import {uniqueBridge} from '../../guided/engine/hs/hs-unique-bridge.js';
import {explainLemma} from '../formal/formal-lemma-readings.mjs';
import {bookProofTargets} from '../../guided/engine/hs/hs-book-targets.js';
import {roomRules} from '../../guided/engine/hs/hs-experiments.js';
import {courseDefinitionRules} from '../../guided/engine/hs/hs-course-definitions.js';
const json=async file=>JSON.parse(await readFile(new URL(file,import.meta.url),'utf8'));
const [catalog,mapTargets,existing,rewards]=await Promise.all(['../../guided/data/catalog.json','../../guided/data/hs-targets-v2.json','../../guided/content/proof-walkthroughs.json','../../guided/data/rewards.json'].map(json));
const targets=bookProofTargets(mapTargets);
const p=new HSParser(),parse=(v,t)=>p.parse(v,t);
const verifyOnly=process.argv.includes('--verify');
const extensions=[];
const toolFiles=await readdir(new URL('../formal/',import.meta.url));
for(const [name,entry] of [['formal-number-proofs.mjs','buildNumberProofs'],['formal-number-calculations.mjs','buildNumberCalculations']]){
 if(toolFiles.includes(name))extensions.push((await import('../formal/'+name))[entry]);
}
function layer(rules){
 const l=Object.assign(Object.create(HSLayer.prototype),{hilbertSystem:new HilbertSystem(),ruleList:[],ruleListView:{idCounter:1,refresh(){}}});
 l.addRules(rules,{refresh:false});return l;
}
const source=layer(initialCreativeRules+'\n'+courseDefinitionRules(()=>true)),sys=source.hilbertSystem;
source.addRules('BookUnique:'+uniqueBridge.signature+';'+uniqueBridge.commands.join(';'),{refresh:false});
const dir=new URL('../../saves/',import.meta.url),file=(await readdir(dir)).find(s=>s.endsWith('.txt'));
const code=new LegacyCodec('survival').deserializeStr((await readFile(new URL(file,dir),'utf8')).trim()).split('-(=)-');
const legacy=openLegacyWorkspace(true);
new SavesParser().deserialize(legacy,code[2]);
legacy.formalSystem.fastmetarules='cvuqe><:#zZQRR';
const migration=createClassicMigration(legacy,source);
for(const name of legacy.deductions){
 if(verifyOnly||process.env.GUIDE_QUICK)break;
 const old=legacy.formalSystem.deductions[name];
 if(old?.steps?.length&&old.from.endsWith('*'))try{migration.useRule(name)}catch{}
}
const oldPlan=oldPlanner(legacy);
function match(pattern,value,bindings){
 if(pattern.isReplvar()){
   const n=pattern.name;
   if(bindings.has(n))return bindings.get(n).equal(value);
   bindings.set(n,value);return true;
 }
 return pattern.name===value.name&&pattern.nodes.length===value.nodes.length&&pattern.nodes.every((x,i)=>match(x,value.nodes[i],bindings));
}
const defs=new Map();
function rulesFor(ids){
 const key=[...ids].sort().join(' ');
 if(!defs.has(key))defs.set(key,(getSurvivalRules(ids,new Map())||initialSurvivalRules)+'\n'+courseDefinitionRules(id=>ids.has(id)));
 return defs.get(key);
}
const templateRules=new Map();
const rooms={790:'apn5',794:'asep'};
function setup(ids,line){
 const text=rulesFor(ids)+(rooms[line]?'\n'+roomRules[rooms[line]]:'');
 if(!templateRules.has(text))templateRules.set(text,layer(text).hilbertSystem.rules);
 const hs=new HilbertSystem();hs.rules=new Map(templateRules.get(text));
 return Object.assign(Object.create(HSLayer.prototype),{hilbertSystem:hs,ruleList:[],survivalAccess:new SurvivalAccess(ids)});
}
function stage(q) {
 const n=q.sourceLine;
 const ids=new Set([...toolsFor(q),...walkthroughPacksFor(q)]);
 if(n>208)ids.add('.prop');
 if(n>397)ids.add('.1st');
 if(n>=403)ids.add('mnt');
 if(n>722||[575].includes(n))ids.add('kit+*');
 if(n>=515)ids.add('.zfc');
 if(n>=703&&n<=780)ids.add('natop');
 if(n>=291)ids.add('mcpt');else ids.delete('mcpt');
 if(n>=371)ids.add('mcvt');
 if(n===344)for(const id of ['aSep','mcvt','dE','.prop'])ids.add(id);
 if(n===356)for(const id of ['peano','a7','a8','mcvt','.1st'])ids.add(id);
 if(n===572||n===573)for(const id of ['natop','add-mul','peano'])ids.add(id);
 if(n===519)for(const id of ['dsub','d{@|}'])ids.add(id);
 if(n===646||n===649)for(const id of ['dSd0','peano','add-mul','d<=','kit+*'])ids.add(id);
 if(n===668)ids.add('peano');
 if(n===794)ids.add('d{.}');
 if(n===1711||n===1732)for(const id of ['macro','dE!','dE','1st','a7','a8','.prop','.1st','aSep','aExt','aInf','d{}','dU','d{.}'])ids.add(id);
 if(n<208)ids.delete('mct');
 if(n===45)ids.add('macro');
 for(const r of proofUnlocks)if(r.lines.includes(n))for(const t of r.tools)ids.delete(t);
 return ids;
}
function dataFor(goal){
 const rule=goal.includes('⊢'),nodes=rule?parse(goal,'rule').nodes:[parse(goal,'wff')];
 return {rule,conclusion:nodes.at(-1),inputs:nodes.slice(0,-1)};
}
function validate(q,sheets,ids){
 const l=setup(ids,q.sourceLine),hs=l.hilbertSystem,root=[],used=new Set();
 for(const s of sheets){
   hs.loadContext(hs.createEmptyContext());const results=[];
   for(const text of s.commands){
     const cmd=parse(text,'cmd'),n=cmd.nodes[0];
     l.survivalAccess.checkCommand(cmd.name);
     if(cmd.name==='d'){
       l.survivalAccess.checkRuleName(n,hs);
       const d=hs.isMsbtDname(n)?undefined:hs.getD(n);
       l.survivalAccess.checkScope(hs.activeProp,d);
       const collect=n=>n.nodes.length?n.nodes.forEach(collect):used.add(n.name);
       collect(n);
     }else if(['mcpt','mcnt'].includes(cmd.name))l.survivalAccess.checkScope(hs.activeProp);
     hs.fromCmd([cmd]);
     const last=hs.getP('-1');
     results.push(cmd.name==='m'?'录得 '+hs.rules.get(n.name):cmd.name==='cd'?'返回外层证明':last?.ast.toString()||'');
   }
   root.push({ctx:hs.saveContext()});s.results=results;
 }
 l.sheetGui={sheets:root,saveCurrentSheet(){}};
 const goal=targets[q.sourceLine],rule=goal.includes('⊢');
 if(rule){
   const last=sheets.at(-1).commands.at(-1),cmd=parse(last,'cmd');
   assert.equal(cmd.name,'m');
   assert(parse(hs.rules.get(cmd.nodes[0].name).toString(),'rule').equal(parse(goal,'rule')));
 }
 assert(rule?l.checkRuleGate(parse(goal,'rule')):l.checkPropGate(parse(goal,'wff')));
 if(q.sourceLine===1732){
   const signature=parse(goal,'rule');
   const unguarded=signature.nodes.slice(1,-1).join(',')+'⊢'+signature.nodes.at(-1);
   assert(!l.checkRuleGate(parse(unguarded,'rule')),'丢失收集性质的自由变量条件');
 }
 return used;
}
function plan(q,ids){
 const n=q.sourceLine,goal=targets[n],g=dataFor(goal);
 if(existing[n])return existing[n].map(s=>({title:s.title,why:s.statement?'这里要单独证明 '+s.statement:'',commands:s.commands}));
 const input=g.inputs.filter(a=>!a.toString().startsWith('#'));
 const hypotheses=g.inputs.map(x=>'hyp '+x);
 const finish=body=>[...hypotheses,...body,...(g.rule?['m solution'+n]:[])];
 const plans=[];
 for(const build of extensions){
  try{const sections=build(n,sys.rules);if(sections?.length)plans.push({sections});}
  catch(err){if(process.env.GUIDE_DEBUG)console.error(n,err);}
 }
 try{const derivationSource=rooms[n]?layer(initialCreativeRules+'\n'+roomRules[rooms[n]]).hilbertSystem:sys;
  const hand=derive(n,derivationSource,g.inputs);if(hand)plans.push({body:finish(hand)});}
 catch(error){if(process.env.GUIDE_LINES)console.error('推演',n,error);}
 if(recipes[n])plans.push({body:finish(recipes[n].split(';'))});
 const rawRules=[...sys.rules.entries()].filter(([,r])=>!r.error);
 for(let cut=0;cut<=4;cut++){
   let goal=g.conclusion;
   const inputs=input.map(x=>({ast:x,row:g.inputs.indexOf(x)+1})),opening=[];
   for(let i=0;i<cut;i++){
     if(goal.name==='>'){opening.push('cond '+goal.nodes[0]);inputs.push({ast:goal.nodes[0],row:g.inputs.length+i+1});goal=goal.nodes[1];}
     else if(goal.name==='\\a'){opening.push('var '+goal.nodes[0]);goal=goal.nodes[1];}
     else{goal=null;break;}
   }
   if(!goal)break;
   for(const [name,r] of rawRules){
     const bind=new Map(),refs=[];
     if(!match(r.conclusion,goal,bind))continue;
     let ok=true;
     for(const c of r.conditions){
       let found=false;
       for(const {ast,row} of inputs){
         const test=new Map(bind);
         if(match(c,ast,test)){for(const pair of test)bind.set(...pair);refs.push(row);found=true;break;}
       }
       if(!found){ok=false;break;}
     }
     if(!ok||r.replaceNames.some(([v])=>!bind.has(v)))continue;
     const use=[name,...refs,...r.replaceNames.map(([v])=>bind.get(v).toString())].join(' ');
     plans.push({body:finish([...opening,use,...(opening.length?['cd 0']:[])]),name});
   }
 }
 if(n<315||[682,684,686,687,689,698,700].includes(n)){
   const statement=[...input,g.conclusion].map(x=>'('+x+')').join('→');
   plans.push({body:finish(['mcpt '+statement,...input.map((x,i)=>'mp '+(g.inputs.length+i+1)+' '+(g.inputs.indexOf(x)+1))])});
 }
 for(const plan of plans){
   try{
     const l=setup(ids,n),hs=l.hilbertSystem,sheets=[],alias=new Map();
     function compile(dname){
       if(dname.nodes.length){dname.nodes.forEach(compile);return;}
       const name=dname.name;
       if(name==='#'||name==='msbt>'||name==='msbt<')return;
       if(alias.has(name)){dname.name=alias.get(name);return;}
       const orig=sys.rules.get(name);
       try{if(!hs.getD(dname).error)return;}catch{}
       if(!orig?.step?.length)throw Error('缺少 '+name);
       const id='guide'+n+'r'+(alias.size+1);alias.set(name,id);
       const ctx=hs.saveContext();hs.loadContext(hs.createEmptyContext());
       try{sheet('引理 '+(sheets.length+1),[...sys.genCmd(orig.step),'m '+id],orig.toString());}
       finally{hs.loadContext(ctx);}
       dname.name=id;
     }
     function sheet(title,commands,why){
       const output=[];
       for(let text of commands){
         const cmd=parse(text,'cmd'),head=cmd.nodes[0];
         if(cmd.name==='d'){
           const start=head.start,end=head.end;compile(head);
           text=(text.slice(0,start)+head+text.slice(end)).replace(/^d\s+/,'');
         }
         hs.fromCmd([parse(text,'cmd')]);output.push(text);
       }
       sheets.push({title,why,commands:output});
     }
     if(plan.sections){
       for(const s of plan.sections){
         hs.loadContext(hs.createEmptyContext());
         sheet(s.title,s.commands,s.why);
       }
     }else sheet('完成本题',plan.body,'');
     validate(q,sheets,ids);
     return sheets;
   }catch(err){if(process.env.GUIDE_DEBUG)console.error(n,plan.body?.[0]||plan.sections?.[0].title,err)}
 }
 return oldPlan(q,goal,setup(ids,n),s=>validate(q,s,ids))||[];
}
if(verifyOnly){
 const saved=await json('../../guided/solutions/formal.json');
 assert.deepEqual(Object.keys(saved).sort(),Object.keys(targets).sort());
 let verified=0;
 for(const q of catalog.filter(q=>saved[q.sourceLine]?.sections)){
  const g=saved[q.sourceLine],stageTools=stage(q);
  for(const t of g.tools)assert(stageTools.has(t),q.sourceLine+' 使用了尚未获得的工具 '+t);
  const replay=structuredClone(g.sections);
  validate(q,replay,new Set(g.tools));
  assert.deepEqual(replay,g.sections,'页面上的回显与内核不同 '+q.sourceLine);
  verified++;
 }
 console.log('已逐题回放 '+verified+' 份推理层攻略。');
}else{
const out={};const pending=[];
for(const q of catalog.filter(q=>Object.hasOwn(targets,q.sourceLine))){
 if(process.env.GUIDE_LINES&&!process.env.GUIDE_LINES.split(',').includes(String(q.sourceLine)))continue;
 const n=q.sourceLine,l=lessonFor(q),ex=explorationFor(q),paid=fsPaidHints.find(h=>h.line===n);
 const text=[...(paid?.paragraphs||[]),...l.steps.flatMap(s=>[s.detail]).filter(Boolean)];
 const guide={insight:text[0],hints:[...new Set(text.slice(1).filter(x=>x!==text[0]))]};
 if(rooms[n])guide.note=n===790?'在归纳实验室打开这份证明。apn5x 会捕获平时应当自由的 x。':'在分离实验室打开这份证明。asepx 允许筛选条件直接用到要构造的集合。';
 if(!guide.hints.length)guide.hints=[l.steps[0].hint];
 if(ex){guide.insight=ex.reason;guide.hints=[ex.basis,ex.prompt];guide.note=ex.assessment;}
 else{
   const ids=stage(q),sheets=plan(q,ids);
   if(sheets.length){
     try{
       validate(q,sheets,ids);
       // Minimize against real survival rewards. A proof may rely on a pack
       // even when none of its command strings resembles the pack's name.
       for(const id of [...ids]){
         const reduced=new Set(ids);reduced.delete(id);
         try{validate(q,sheets,reduced);ids.delete(id)}catch{}
       }
       validate(q,sheets,ids);
       guide.tools=[...ids];guide.sections=sheets;
       for(const s of guide.sections){if(!s.why)s.why=guide.insight;else explainLemma(s);}
     }catch(err){console.error(n,String(err?.message||err));}
   }
   if(!guide.sections)pending.push(n);
 }
 out[n]=guide;
}
console.log('已验题',Object.values(out).filter(v=>v.sections).length,'待完成',pending.join(','));
const output=new URL('../../guided/solutions/formal.json',import.meta.url);
if(process.env.GUIDE_LINES)console.log(Object.fromEntries(Object.entries(out).map(([k,e])=>[k,e.sections?.map(s=>s.commands.length)])));
if(process.argv.includes('--write')){
 await mkdir(new URL('.',output),{recursive:true});
 const tempDir=new URL('../../tmp/build/',import.meta.url);
 await mkdir(tempDir,{recursive:true});
 const lock=new URL('formal.json.lock',tempDir),tmp=new URL('formal.'+process.pid+'.tmp',tempDir);
 for(let tries=0;;tries++){
  try{await mkdir(lock);break;}catch(e){if(e.code!=='EEXIST'||tries>=100)throw e;}
  await new Promise(resolve=>setTimeout(resolve,100));
 }
 try{
  const next=process.env.GUIDE_LINES?Object.assign(await json('../../guided/solutions/formal.json'),Object.fromEntries(Object.entries(out).filter(([,entry])=>entry.sections))):out;
  await writeFile(tmp,JSON.stringify(next)+'\n');await rename(tmp,output);
 }finally{await rm(tmp,{force:true});await rm(lock,{recursive:true});}
}else if(!process.env.GUIDE_LINES)assert.deepEqual(await json('../../guided/solutions/formal.json'),out);
}

