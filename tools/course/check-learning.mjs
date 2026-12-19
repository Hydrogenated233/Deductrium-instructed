import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {sections as fs,lessonFor as fsLesson} from '../../guided/content/logic/fs.mjs';
import {sections as tt,lessonFor as ttLesson} from '../../guided/content/types/tt.mjs';
import {buildLibrary,newBook,chapters,chapterIntros} from '../../guided/course/library.mjs';
import {groupSpecs,purposes} from '../../guided/content/curriculum.mjs';
import {reflectionQuestions} from '../../guided/content/questions/reflection-questions.mjs';
import {questionStatement} from '../../guided/content/statements/statements.mjs';
import {ASTParser as FormalParser} from '../../guided/engine/fs/astparser.js';
import {ASTParser as TypeParser} from '../../guided/engine/tt/astparser.js';
import {courseReadings} from '../../guided/course/readings.mjs';
import {metatheorems} from '../../guided/content/logic/metatheorems.mjs';
import {explorationFor} from '../../guided/content/explorations.mjs';
import {typeConstructions} from '../../guided/content/types/type-constructions.mjs';
import {proofUnlocks,requiredProofTools} from '../../guided/course/proof-unlocks.mjs';
import {initFormalSystem} from '../../guided/engine/fs/initial.js';
import {Polygon} from '../../original/deductrium-20261212/deductrium-main/js/hy/tiling.js';
import {initMap,blockMap} from '../../original/deductrium-20261212/deductrium-main/js/hy/maploader.js';
const qs=JSON.parse(await readFile(new URL('../../guided/data/catalog.json',import.meta.url),'utf8'));
const certificates=Object.assign({},...await Promise.all(['milestones','tt-proofs'].map(async name=>
  JSON.parse(await readFile(new URL('../../guided/data/'+name+'.json',import.meta.url),'utf8')))));
const sections=[...fs,...tt],library=buildLibrary(qs,sections,fsLesson,ttLesson);
assert.deepEqual(chapters.map(c=>c.label),['序章','第一章','第二章','第三章','第四章','第五章','第六章','第七章','第八章','第九章']);
for(const {id} of chapters)assert(chapterIntros[id]?.every(Boolean)&&library.byChapter.get(id).length,'empty chapter '+id);
assert.deepEqual(chapters.flatMap(c=>library.byChapter.get(c.id)),sections,'book and index section order');
assert.deepEqual(library.byChapter.get('arithmetic').map(s=>s.id),
  ['arith-rec','arith-ind','arith-order','arith-prime','arith-experiment']);
assert.deepEqual(library.byChapter.get('numbers').map(s=>s.id),
  ['sets-int','arith-signed','arith-fractions','arith-cuts','arith-limits']);
const priority=library.routeSections.map(s=>s.id);
assert.deepEqual(new Set(priority),new Set(sections.map(s=>s.id)));
assert(priority.indexOf('sets-int')<priority.indexOf('sets-omega'));
assert(priority.indexOf('arith-signed')<priority.indexOf('arith-experiment'));
assert.deepEqual(Object.keys(groupSpecs).sort(),sections.map(s=>s.id).sort());
assert.deepEqual(new Set(metatheorems.map(c=>c.id)),new Set(Object.keys(initFormalSystem(true).fs.metaRules)));
assert.deepEqual(Object.fromEntries(['p','d','t','t:='].map(k=>[k,qs.filter(q=>q.kind===k).length])),{p:183,d:75,t:319,'t:=':17});
assert.equal(library.byId.size,594);assert.equal(library.sectionMap.size,sections.length);
assert.deepEqual(new Set(Object.keys(reflectionQuestions).map(Number)),new Set(qs.map(q=>q.sourceLine)));
const formalParser=new FormalParser(),typeParser=new TypeParser();
for(const q of qs){
  const displayed=questionStatement(q);
  if(q.kind==='t:='){
    const wording=text=>text.replace(/[\s，。]/g,'');
    assert.equal(wording(displayed),wording(q.statement),'定义或计算条件被改动 '+q.sourceLine);
  }else if(displayed!==q.target){
    const parser=q.kind==='t'?typeParser:formalParser;
    assert.deepEqual(parser.parse(displayed.replaceAll('\n',' ')),parser.parse(q.target),'题面分行改变了公式 '+q.sourceLine);
  }
  const prompt=reflectionQuestions[q.sourceLine];
  assert(prompt.trim().endsWith('？'),'missing opening question '+q.sourceLine);
  assert(!library.byId.get(q.id).steps.some(step=>prompt===step.detail),'opening question repeats the worked answer '+q.sourceLine);
}
const statementAt=line=>questionStatement(qs.find(q=>q.sourceLine===line));
assert.equal(statementAt(1438).split('\n').length,1,'code_nat 的一句要求应自然换行');
assert.deepEqual(statementAt(1596).split('\n').slice(1),[
  '若列表非空则输出最后一个放入的值 some x','若列表为 nil 则输出 none','如 lastList Bool (cons 1b (cons 0b nil)) === some 1b'
]);
assert.equal(statementAt(576).split('\n').at(-1),'⊢Z((x1a+y1a,x2a+y2a))=Z((x1b+y1b,x2b+y2b))');
for(const reading of courseReadings){
  assert(library.sectionMap.has(reading.section)&&reading.paragraphs.length);
  if(reading.exercise)assert(library.bySection.get(reading.section).some(q=>q.sourceLine===reading.exercise),'misplaced reading: '+reading.title);
}
const wellOrderReadings=courseReadings.filter(r=>r.exercise===657);
assert.equal(wellOrderReadings.length,4);
for(const {title,paragraphs} of wellOrderReadings){
  for(const text of [title,...paragraphs])assert.doesNotMatch(text,/\?{3,}|\uFFFD/,'良序讲义出现损坏的文字');
}
const itemAt=line=>[...library.byId.values()].find(q=>q.sourceLine===line);
assert.deepEqual(library.namedInputs.get(itemAt(1044).id).map(q=>q.name),[':=ftr']);
assert.deepEqual(library.namedInputs.get(itemAt(1572).id).map(q=>q.name),[':=Fin']);
assert(library.usesOfDefinition.get(itemAt(1569).id).includes(itemAt(1572)));
const counterexamplesAndBlockedGates=[337,338,353,360,807,809,810,1085,1144,1375,1379,1467,1469,1512,1522,1562,2782];
assert.deepEqual([...library.byId.values()].filter(q=>q.challenge).map(q=>q.sourceLine).sort((a,b)=>a-b),counterexamplesAndBlockedGates);
// Proven later, long proofs and correctly scoped wrong-axiom experiments are ordinary exercises.
for(const line of [344,356,657,780,790,794,1410])assert.equal(explorationFor({sourceLine:line}),null);
// A reward can be reached from gates declared hundreds of lines later.
// Check physical adjacency in the original map, not just nearby lines of code.
const polygon=new Polygon(6,4);initMap(polygon);
const byHash=new Map(qs.map(q=>[q.hash,q]));
const warnedGates=new Set();
for(const [hash,tile] of blockMap){
  if(tile.text!=='你永远别想拿到这个奖励！')continue;
  for(let side=0;side<6;side++){
    const [neighbor]=polygon.getNeighborAndDir(hash.split(',').map(Number),side,true);
    const q=byHash.get(neighbor.join(','));
    if(q){warnedGates.add(q.sourceLine);assert(explorationFor(q),'unmarked unreachable reward at '+q.sourceLine)}
  }
}
assert.deepEqual([...warnedGates].sort((a,b)=>a-b),[337,338,353,360,1467,1469,1512,1522]);
const first=newBook(),completed=newBook();
assert(library.isOpen(library.sectionMap.get('pro-first'),first));
assert(!library.isOpen(library.sectionMap.get('logic-macro'),first));
first.passed.push('aa');assert(library.isOpen(library.sectionMap.get('logic-macro'),first));
const seen=new Set();
for(const s of sections){
  assert(chapters.some(c=>c.id===s.chapter),s.id);
  assert(s.lead?.length&&s.blocks?.length&&s.tools?.length,'missing text: '+s.id);
  const gate=library.gates.get(s.id),items=library.bySection.get(s.id);
  assert(items.length,'empty section: '+s.id);
  const groups=groupSpecs[s.id];
  for(const g of groups)assert(g.title&&g.intro&&g.lines.length,'empty exercise group '+s.id);
  assert.deepEqual(groups.flatMap(g=>g.lines).sort((a,b)=>a-b),items.map(q=>q.sourceLine).sort((a,b)=>a-b),'exercise grouping '+s.id);
  if(gate){
    assert(!gate.challenge,'challenge prerequisite: '+gate.id);
    assert(certificates[gate.sourceLine],'unverified milestone: '+s.id+' / '+gate.sourceLine);
  }
  for(const q of items){
    const exploration=explorationFor(q);
    assert.equal(!!exploration,q.challenge,'exploration label '+q.sourceLine);
    if(exploration)assert(exploration.basis&&exploration.prompt&&exploration.assessment&&exploration.reason,'missing exploration explanation '+q.sourceLine);
    assert(purposes[q.sourceLine]?.trim(),'missing purpose '+q.sourceLine);
    assert(!seen.has(q.id));seen.add(q.id);assert(q.title&&q.reading&&q.steps.length,'empty lesson '+q.sourceLine);
    for(const step of q.steps)assert(step.title&&step.hint&&step.detail,'empty step '+q.sourceLine);
  }
}
// Complete actual section entrance proofs, without implicitly passing representative exercises.
assert.deepEqual(new Set(library.prerequisites.keys()),new Set(sections.map(s=>s.id)));
for(const id of library.routeKeys)assert(!library.byId.get(id).challenge,'exploration blocks a section: '+id);
for(let n=0;n<sections.length;n++){
  const before=completed.passed.length;
  for(const s of sections)if(library.isOpen(s,completed)){
    for(const q of library.bySection.get(s.id)){
      if(library.routeKeys.has(q.id)&&!completed.passed.includes(q.id))completed.passed.push(q.id);
    }
  }
  if(before===completed.passed.length)break;
}
assert(sections.every(s=>library.isOpen(s,completed)),'unreachable section');
for(const line of [522,1719,1425]){
  const q=itemAt(line);
  assert(!library.routeKeys.has(q.id)&&!proofUnlocks.some(route=>route.lines.includes(line)),'optional prize gates further work: '+line);
}
const oldBook=newBook();
oldBook.historical.push(itemAt(1668).id);
oldBook.opened.push('tt-infinite');
library.retainPreviousAccess(oldBook,undefined);
assert(library.isOpen(library.sectionMap.get('tt-int'),oldBook),'keep a section opened by its former entrance');
assert(oldBook.opened.includes('tt-infinite'));
assert.deepEqual(oldBook.passed,[]);
const revisedBook=newBook();
revisedBook.historical.push(itemAt(1668).id);
library.retainPreviousAccess(revisedBook,revisedBook.routeRevision);
assert(!library.isOpen(library.sectionMap.get('tt-int'),revisedBook));
const olds=newBook();olds.legacyTools=['ttS1','ttindS1'];library.recover(olds);
assert(tt.some(s=>s.legacy.includes('ttS1')&&library.isOpen(s,olds)));
assert(tt.find(s=>s.id===library.resumeAfterImport(olds).section).legacy.includes('ttindS1'));
const earlier=newBook();earlier.legacyTools=['peano'];library.recover(earlier);
assert(fs.find(s=>s.id===library.resumeAfterImport(earlier).section).legacy.includes('peano'));
const integerArchive=newBook();integerArchive.legacyTools=['dZ'];library.recover(integerArchive);
assert(library.isOpen(library.sectionMap.get('sets-int'),integerArchive));
assert.equal(library.resumeAfterImport(integerArchive).section,'sets-int');
const oldIntegerBook=newBook();
oldIntegerBook.historical.push(itemAt(564).id);
library.retainPreviousAccess(oldIntegerBook,undefined);
assert(library.isOpen(library.sectionMap.get('sets-int'),oldIntegerBook));
assert(!library.isOpen(library.sectionMap.get('arith-signed'),oldIntegerBook));
for(const [id,lines] of [['sets-int',[567]],['arith-signed',[581,575]],['arith-experiment',[728]],
    ['arith-fractions',[763]],['arith-cuts',[2810]],['arith-limits',[2810]]]){
  assert.deepEqual(library.prerequisites.get(id),lines.map(line=>itemAt(line).id),id);
}
assert(!library.isOpen(library.sectionMap.get('sets-infinite'),integerArchive),'native integer definition opens an unrelated sibling');
assert.deepEqual(integerArchive.passed,[]);
assert.equal(olds.passed.length,0);
const definitionEntries=typeConstructions.filter(c=>c.kind==='definition');
assert.deepEqual(definitionEntries.map(c=>c.line).sort((a,b)=>a-b),qs.filter(q=>q.kind==='t:=').map(q=>q.sourceLine));
for(const card of typeConstructions){
  assert(qs.some(q=>q.kind.startsWith('t')&&q.sourceLine===card.line),'unknown construction source '+card.line);
  if(card.kind==='definition')assert.deepEqual(card.tools,[],'a user definition must be supplied by the notebook');
  for(const tool of card.tools){
    assert(proofUnlocks.some(r=>r.lines.includes(card.line)&&r.tools.includes(tool)),'unsourced tool '+tool+' at '+card.line);
  }
}
// Reading in the displayed order should never lead to an example that requires
// a construction assigned later in that same section.
for(const s of tt){
  const ordered=groupSpecs[s.id].flatMap(g=>g.lines);
  for(const [i,line] of ordered.entries()){
    const q=itemAt(line);
    for(const source of library.namedInputs.get(q.id)||[]){
      assert(ordered.indexOf(source.sourceLine)<i,'late named definition '+source.name+' for '+line);
    }
    for(const tool of requiredProofTools(q)){
      const route=proofUnlocks.find(r=>r.tools.includes(tool));
      for(const source of route?.lines||[])assert(ordered.indexOf(source)<i,'late tool '+tool+' for '+line);
    }
  }
}
console.log(qs.length+' 题，'+sections.length+' 节，'+Object.keys(reflectionQuestions).length+' 道免费设问，'+[...library.byId.values()].reduce((sum,q)=>sum+q.steps.length,0)+' 项局部提示。全书可达。');
