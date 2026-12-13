import assert from 'node:assert/strict';
import {readFile,readdir} from 'node:fs/promises';
import {achievementRows,legacyAchievementEntries,criticalMass,unlistedAchievements,earnedAchievements,recordAchievement,recordCurrencyAchievements,recordZFC,recoverAchievements,mathematicalRewardsAfter} from '../../guided/course/achievements.mjs';
import {nativeAchievements,achievementRows as nativeRows} from '../../guided/data/economy-map.mjs';
import {initialTools,proofUnlocks} from '../../guided/course/proof-unlocks.mjs';
import {tolls} from '../../guided/course/economy.mjs';
import {LegacyCodec} from '../../guided/engine/legacy-codec.js';

const root=new URL('../../',import.meta.url);
const read=file=>readFile(new URL(file,root),'utf8');
const [questions,rewards]=await Promise.all(['catalog','rewards'].map(async name=>JSON.parse(await read('guided/data/'+name+'.json'))));
const index=rows=>new Map(rows.flatMap(row=>[[row.id,row],[row.hash,row]]));
const q=index(questions),r=index(rewards);
const wall=achievementRows.flat();
assert.equal(achievementRows.length,16);
assert(achievementRows.every(row=>row.length===6));
assert.equal(new Set(wall).size,96);
assert.deepEqual(unlistedAchievements,['吹气球(S2)']);
const coded=new Set(Object.values(nativeAchievements));
const original=await read('original/deductrium-20261212/deductrium-main/src/game.ts');
for(const [,name] of original.matchAll(/this\.finishAchievement\("([^"]+)"/g))coded.add(name);
assert.deepEqual(nativeRows.flat().filter(name=>!coded.has(name)),[]);
const oldWall=nativeRows.flat(),changed=wall.filter((name,i)=>name!==oldWall[i]);
assert.deepEqual(changed,['构造自然数集 ω','ω 与 ω∪{ω} 等势','临界质量（累计获得 450 g 推理素）']);
assert.equal(criticalMass,450e6);
const oldFlags=['ω^ω','ω^ω^ω^ω','临界质量（累计获50.1kg推理素）'].map(name=>'[ach]'+name);
const newFlags=changed.map(name=>'[ach]'+name);
for(const flags of [oldFlags,newFlags,[...oldFlags,...newFlags]])assert.deepEqual(earnedAchievements(flags),changed);
const proofKeys=[1711,649].map(n=>questions.find(row=>row.sourceLine===n).hash);
const receipts=[proofKeys.slice(),449e6,1e6,2,1,[],15];
recoverAchievements(receipts,q,r);
assert.deepEqual(receipts[0].filter(key=>newFlags.includes(key)),newFlags);
const saved=structuredClone(receipts);
recoverAchievements(receipts,q,r);assert.deepEqual(receipts,saved);
const exported=structuredClone(receipts);
exported[0]=legacyAchievementEntries(exported[0]);
assert(!exported[0].some(key=>oldFlags.includes(key)||newFlags.includes(key)));
recoverAchievements(exported,q,r);
assert.deepEqual(new Set(exported[0]),new Set(saved[0]));
const imported=[oldFlags.slice(),0,0,0,1,[],15];
recoverAchievements(imported,q,r);
assert.deepEqual(imported[0],oldFlags,'历史奖励不应伪造新题的通过记录');
const mixed=[[...oldFlags,...proofKeys],450e6,0,2,1,[],15];
recoverAchievements(mixed,q,r);
assert.deepEqual(mixed[0].filter(key=>newFlags.includes(key)),[]);
assert.deepEqual(legacyAchievementEntries(mixed[0]),mixed[0]);
assert(coded.has('ω^ω')&&coded.has('ω^ω^ω^ω'));

const peano=new Set(['.pn1','.pn2','.pn3','.pn4','.pn5']);
assert.deepEqual(mathematicalRewardsAfter(q.get('.pn2'),new Set(['.pn2'])),[]);
for(const id of peano)assert.deepEqual(mathematicalRewardsAfter(q.get(id),peano),['del-pn','dSd0']);
const available=new Set([...initialTools,...proofUnlocks.flatMap(route=>route.tools),...tolls.flatMap(gate=>gate.grants)]);
for(const question of questions){
    for(const id of [question.id,...mathematicalRewardsAfter(question,peano)])available.add(id);
}
for(const id of Object.keys(nativeAchievements))assert(available.has(id),'Missing native achievement source '+id);

const flags=[];
['exfalso1','exfalso2','terr1','terr2','ttS2','infprm'].forEach(id=>recordAchievement(flags,id));
assert.deepEqual(earnedAchievements([...flags,'[ach]made up']),['否定爆炸','割让量词的领土','吹气球(S2)','质数有无穷个']);
const currency=[];
for(const [total,count] of [[1,1],[39,1],[40,2],[999,2],[1000,3],[1e6,4],[450e6-1,4],[450e6,5],[50.1e9,5]]){
    recordCurrencyAchievements(currency,true,false,total);assert.equal(currency.length,count);
}
recordCurrencyAchievements(currency,false,true,50.1e9);assert.equal(currency.length,6);
const zfc=[];
recordZFC(zfc,id=>id!=='aChoice');assert.equal(zfc.length,0);
recordZFC(zfc,()=>true);recordZFC(zfc,()=>true);assert.deepEqual(zfc,['[ach]集齐所有ZFC公理']);

const historical=[[q.get('aa').hash,r.get('mvt').hash],39,1,1,0,[1,2,3,4,5],15];
const numbers=[[r.get('dQ/').hash,q.get('Cauchy2R@R').hash],0,0,0];
recoverAchievements(numbers,q,r);
recoverAchievements(numbers,q,r);
assert.deepEqual(earnedAchievements(numbers[0]),['乘乘除除(Q)','完完备备(R)']);
recoverAchievements(historical,q,r);
assert.deepEqual(earnedAchievements(historical[0]),['我推出我','概括一切（概括元定理）','第一次消费','吃素啦','素食主义者（累计获40µg推理素）']);
assert(!earnedAchievements(historical[0]).some(name=>changed.includes(name)));

for(const line of [790,794]){
    const task=questions.find(row=>row.sourceLine===line);
    assert.equal(task.target.replaceAll(' ',''),'⊢$1');
    assert(!Object.hasOwn(nativeAchievements,task.id),'实验题新增了直接成就 '+line);
}
console.log('成就墙 96 项、墙外 S² 成就、同名触发条件、错误公理实验和金额门槛核对通过。');
if(!process.argv.includes('--no-save')){
    const file=(await readdir(new URL('saves/',root))).find(name=>name.endsWith('.txt'));
    const parts=new LegacyCodec('survival').deserializeStr((await read('saves/'+file)).trim()).split('-(=)-');
    const fixture=JSON.parse(parts[0]),prior=structuredClone(fixture);
    recoverAchievements(fixture,q,r);
    assert.deepEqual(legacyAchievementEntries(fixture[0]),prior[0]);
    assert.deepEqual(fixture.slice(1),prior.slice(1));
    const priorAwards=earnedAchievements(prior[0]);
    assert.equal(priorAwards.length,57);
    assert(priorAwards.every(name=>earnedAchievements(fixture[0]).includes(name)));
    console.log('存档样本中的 57 项历史成就与导入前一致。');
}
