import assert from 'node:assert/strict';
import {mapLine} from '../build/map-lines.mjs';
import {readFile} from 'node:fs/promises';
import {mapData} from '../../original/deductrium-20261212/deductrium-main/js/hy/map.js';
import {initMap,blockMap} from '../../original/deductrium-20261212/deductrium-main/js/hy/maploader.js';
import {Polygon} from '../../original/deductrium-20261212/deductrium-main/js/hy/tiling.js';
import {tollAudit} from '../../guided/content/toll-audit.mjs';
import {account,buyToll,recognizeLegacyAccess,tolls,hintStepsFor} from '../../guided/course/economy.mjs';
import {proofUnlocks,requiredProofTools} from '../../guided/course/proof-unlocks.mjs';
import {lessonFor as formalLesson} from '../../guided/content/logic/fs.mjs';
import {lessonFor as typeLesson} from '../../guided/content/types/tt.mjs';
import {metatheorems} from '../../guided/content/logic/metatheorems.mjs';

const catalog=JSON.parse(await readFile(new URL('../../guided/data/catalog.json',import.meta.url),'utf8'));
const questions=new Map(catalog.map(q=>[q.sourceLine,q]));
const nativeSource=mapData.split('\n');
const polygon=new Polygon(6,4);
initMap(polygon);
const fees=new Map();
for(const [hash,tile] of blockMap){
    if(tile.type!==2||(!tile.text.startsWith('通过此门需消耗推理素')&&tile.name!=='mct2mdt'))continue;
    const [,amount,unit]=tile.text.match(/消耗推理素([\d.]+)(µg|mg|kg|g)$/);
    fees.set(hash,Number(amount)*({µg:1,mg:1000,g:1e6,kg:1e9}[unit]));
}
assert.equal(fees.size,78);
assert.equal(tollAudit.length,fees.size);
assert.equal(new Set(tollAudit.map(row=>row.sourceLine)).size,fees.size);
assert.deepEqual(new Set(tollAudit.map(row=>row.hash)),new Set(fees.keys()));
const byLine=new Map(tollAudit.map(row=>[row.sourceLine,row]));
const bookFees=new Map(tolls.map(row=>[row.sourceLine,row]));
assert.equal(bookFees.size,tolls.length);
const dispositions=new Set(['entry','tool','hint','free','lesson-hint','merged-hint','proof','merged','world']);
for(const row of tollAudit){
    const tile=blockMap.get(row.hash),label=tile.text.replaceAll('\n','[n]');
    assert(nativeSource[mapLine(row.sourceLine)-1].endsWith(label),'wrong native line '+row.sourceLine);
    assert.equal(row.id,tile.name||row.hash);
    assert.equal(row.cost,fees.get(row.hash));
    assert(dispositions.has(row.category)&&row.reason&&row.title);
    row.related.forEach(line=>assert(questions.has(line),'missing related exercise '+line));
    const gate=bookFees.get(row.sourceLine);
    assert.equal(Boolean(gate||row.sourceLine===1241),['entry','tool','hint'].includes(row.category),'disposition '+row.sourceLine);
    if(!gate)continue;
    assert.equal(row.cost,gate.nativeCost);
    assert.equal(gate.cost,gate.hintCost??row.cost);
    if(gate.hintCost!==undefined){
        assert.equal(row.category,'hint');
        assert(gate.hintCost>0&&gate.hintCost<=row.cost);
        assert.deepEqual(gate.grants,[]);
    }
    assert.equal(row.category,gate.hint?'hint':gate.lines.length?'entry':'tool');
    assert([...(gate.near||[]),...gate.lines,...(gate.hintFor||[]),...(gate.after||[])].length);
    for(const alias of gate.legacyEntrances||[])assert.equal(byLine.get(alias)?.category,'merged');
}
assert.equal(hintStepsFor(questions.get(1242)).reduce((sum,tier)=>sum+tier.cost,0),byLine.get(1241).cost);
const image=bookFees.get(535);
assert.equal(image.cost,byLine.get(535).cost);
assert.deepEqual(image.lines,[]);
for(const n of [578,579,581]){
    assert(image.near.includes(n)&&requiredProofTools(questions.get(n)).includes('d{|@}'));
}
for(const n of [575,576])assert(!requiredProofTools(questions.get(n)).includes('d{|@}'));
assert.deepEqual(bookFees.get(1269).after,[1257]);

// Exercise hints and the rule card preserve what the original reading gates taught.
const mappedHints=new Map([[411,[443,'外延']],[458,[460,'分离']],
    [634,[609,'归纳']],[848,[849,'函数']],[1406,[1410,'区间']]]);
for(const [fee,[line,term]] of mappedHints){
    const q=questions.get(line),lesson=(q.kind.startsWith('t')?typeLesson:formalLesson)(q);
    assert.equal(byLine.get(fee).category,'lesson-hint');
    assert(!bookFees.has(fee));
    assert(lesson.steps.length&&JSON.stringify(lesson).includes(term),'missing lesson for '+line);
}
const cmt=JSON.stringify(metatheorems.find(rule=>rule.id==='cmt'));
for(const [fee,examples] of [[314,['::a,b,c',':a,:b,c']],[315,[':a:b,c',':#:<a1,c.t']]]){
    assert.equal(byLine.get(fee).category,'free');
    assert(!bookFees.has(fee)&&examples.every(example=>cmt.includes(example)));
}

// Several identically priced stations are on different branches. Use the final
// six neighbours, independently of declaration order and player-facing titles.
for(const [line,expected] of [
    [275,'renameD'],[276,'mkdir'],[406,'aExt'],[406,'peano'],[406,'type'],
    [474,'ifft-EU'],[480,'met'],[499,'omit-fn'],[535,'d{|@}'],[536,'d{@|}'],
    [599,'dZ+'],[740,'ddiv'],[766,'natop'],[919,'tthyp'],[927,'ttacticLR'],
    [1174,'ttfnext'],[1216,'ttaddZ'],[1241,'ttmulZ'],[1258,'ttloop^'],
    [1418,'ttaploop'],[1472,'ttrecS1'],[1609,'del-W'],[1653,'ttpredZ'],
    [1656,'ttnat2Z'],[1660,'ttnegZ'],[1673,'del-ttAleph'],[1734,'.filter'],[1738,'stepw']
]){
    const pos=byLine.get(line).hash.split(',').map(Number);
    const names=Array.from({length:6},(_,dir)=>blockMap.get(polygon.getNeighborAndDir(pos,dir,true)[0].join(','))?.name);
    assert(names.includes(expected),'wrong neighbour '+expected+' for '+line);
}
// A paid suggestion never supplies the mathematical object it describes.
for(const [fee,proof,tool] of [[495,494,'d{}'],[506,505,'d{..}'],[1216,1217,'ttaddZ'],
    [1241,1242,'ttmulZ'],[1258,1257,'ttloop^'],[1275,1271,'ttcode_S1'],[1418,1419,'ttaploop'],
    [1656,1655,'ttnat2Z'],[1660,1658,'ttnegZ'],[1734,1732,'.filter']]){
    assert.equal(byLine.get(fee).category,'hint');
    assert(proofUnlocks.some(route=>route.lines.includes(proof)&&route.tools.includes(tool)),'missing '+tool);
    assert(!tolls.some(gate=>gate.grants.includes(tool)),'paid proof shortcut '+tool);
}
for(const gate of tolls){
    for(const tool of gate.grants)assert(!proofUnlocks.some(route=>route.tools.includes(tool)),'two simultaneous sources for '+tool);
}
const rewards=JSON.parse(await readFile(new URL('../../guided/data/rewards.json',import.meta.url),'utf8'));
const indexed=rows=>new Map(rows.flatMap(item=>[[item.hash,item],[item.id,item]]));
const rewardIndex=indexed(rewards),taskIndex=indexed(catalog);
for(const [oldLine,newLine] of [[625,629],[638,642]]){
    const old=bookFees.get(oldLine),next=bookFees.get(newLine);
    const previous=[[old.hash],next.cost,old.cost,1];
    recognizeLegacyAccess(previous[0],taskIndex,rewardIndex);
    assert(!buyToll(previous,'survival',old.id,rewardIndex,taskIndex));
    assert(buyToll(previous,'survival',next.id,rewardIndex,taskIndex));
    assert(!buyToll(previous,'survival',next.id,rewardIndex,taskIndex));
    assert.deepEqual(previous.slice(1),[0,old.cost+next.cost,2]);
    assert(previous[0].includes('[set]book-hint:'+newLine));
}
for(const [wholeLine,waivedLine] of [[629,625],[642,638]]){
    const whole=bookFees.get(wholeLine),waived=bookFees.get(waivedLine);
    const previous=[[whole.hash],0,whole.cost,1];
    recognizeLegacyAccess(previous[0],taskIndex,rewardIndex);
    assert(!buyToll(previous,'survival',whole.id,rewardIndex,taskIndex));
    assert(!buyToll(previous,'survival',waived.id,rewardIndex,taskIndex));
    assert.deepEqual(previous.slice(1),[0,whole.cost,1]);
    const fresh=[[],whole.cost+waived.cost,0,0];
    assert(buyToll(fresh,'survival',whole.id,rewardIndex,taskIndex));
    recognizeLegacyAccess(fresh[0],taskIndex,rewardIndex);
    assert(buyToll(fresh,'survival',waived.id,rewardIndex,taskIndex));
    assert.deepEqual(fresh.slice(1),[0,whole.cost+waived.cost,2]);
}
for(const n of [578,579,581]){
    const previous=[[questions.get(n).hash],0,0,0];
    recognizeLegacyAccess(previous[0],taskIndex,rewardIndex);
    assert(account(previous,rewardIndex,taskIndex).waivedTolls.includes(image.id));
    assert.equal(buyToll(previous,'survival',image.id,rewardIndex,taskIndex),false);
    assert.deepEqual(previous.slice(1),[0,0,0]);
}
const withIntegerSet=[[rewardIndex.get('dZ').hash],0,0,0];
recognizeLegacyAccess(withIntegerSet[0],taskIndex,rewardIndex);
assert(!account(withIntegerSet,rewardIndex,taskIndex).waivedTolls.includes(image.id));
for(const [oldLine,newLine,expectedRights] of [[1653,1649,['ttsuccZ','ttpredZ']]]){
    const old=byLine.get(oldLine),gate=bookFees.get(newLine);
    const global=[[old.hash],0,old.cost,1,1,[],15];
    recognizeLegacyAccess(global[0],taskIndex,rewardIndex);
    assert.deepEqual(account(global,rewardIndex,taskIndex).waivedTolls,[gate.id]);
    assert.deepEqual(account(global,rewardIndex,taskIndex).paidTolls,[]);
    assert.equal(buyToll(global,'survival',gate.id,rewardIndex,taskIndex),false);
    assert.deepEqual(global.slice(1,4),[0,old.cost,1]);
    assert.deepEqual(gate.grants,expectedRights);
    assert.equal(global[0].length,2); // Original fee receipt and its waiver.
    assert(global[0].includes(old.hash));
    const saved=structuredClone(global);
    recognizeLegacyAccess(global[0],taskIndex,rewardIndex);
    assert.deepEqual(global,saved);
}
for(const gate of tolls.filter(row=>row.hintCost!==undefined)){
    const old=byLine.get(gate.sourceLine),original=[[old.hash],0,old.cost,1];
    recognizeLegacyAccess(original[0],taskIndex,rewardIndex);
    assert(account(original,rewardIndex,taskIndex).paidTolls.includes(gate.id));
    assert.equal(buyToll(original,'survival',gate.id,rewardIndex,taskIndex),false);
    assert.deepEqual(original.slice(1),[0,old.cost,1]);
    const priorReceipt='[set]book-hint:'+gate.sourceLine;
    const prior=[[priorReceipt],gate.cost,0,0];
    recognizeLegacyAccess(prior[0],taskIndex,rewardIndex);
    assert(account(prior,rewardIndex,taskIndex).paidTolls.includes(gate.id));
    assert.equal(buyToll(prior,'survival',gate.id,rewardIndex,taskIndex),false);
    assert.deepEqual(prior,[[priorReceipt],gate.cost,0,0]);
    const fresh=[[],gate.cost,0,0];
    assert.equal(buyToll(fresh,'survival',gate.id,rewardIndex,taskIndex),true);
    const native=gate.cost===old.cost;
    const expected=native?[old.id]:[];
    if(!native||gate.bookReceipt)expected.push(priorReceipt);
    assert.deepEqual(fresh[0].filter(entry=>!entry.startsWith('[ach]')),expected);
    assert(account(fresh,rewardIndex,taskIndex).paidTolls.includes(gate.id));
    assert.deepEqual(fresh.slice(1),[0,gate.cost,Number(native)]);
    assert.equal(buyToll(fresh,'survival',gate.id,rewardIndex,taskIndex),false);
}
const oldDetour=byLine.get(415),previous=[[oldDetour.hash],0,oldDetour.cost,1];
recognizeLegacyAccess(previous[0],taskIndex,rewardIndex);
assert.deepEqual(previous,[[oldDetour.hash],0,oldDetour.cost,1]);
console.log('Verified all '+fees.size+' native tolls against the loaded map, including the receipts for the '+
    tolls.length+' adapted single-payment items.');
