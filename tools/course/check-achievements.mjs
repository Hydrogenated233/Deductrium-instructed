import assert from 'node:assert/strict';
import {readFile,readdir} from 'node:fs/promises';
import {achievementRows,unlistedAchievements,earnedAchievements,recordAchievement,recordCurrencyAchievements,recordZFC,recoverAchievements,mathematicalRewardsAfter} from '../../guided/course/achievements.mjs';
import {nativeAchievements} from '../../guided/data/economy-map.mjs';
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
assert.deepEqual(wall.filter(name=>!coded.has(name)),[]);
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
for(const [total,count] of [[1,1],[39,1],[40,2],[999,2],[1000,3],[1e6,4],[50.1e9,5]]){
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
assert(!earnedAchievements(historical[0]).includes('ω^ω'));

const file=(await readdir(new URL('saves/',root))).find(name=>name.endsWith('.txt'));
const parts=new LegacyCodec('survival').deserializeStr((await read('saves/'+file)).trim()).split('-(=)-');
const fixture=JSON.parse(parts[0]),prior=structuredClone(fixture);
recoverAchievements(fixture,q,r);assert.deepEqual(fixture,prior);
assert.equal(earnedAchievements(fixture[0]).length,57);
console.log('Verified native achievement wall (96), the S² save-only award, aliases, milestones and 57 original save records.');
