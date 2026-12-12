import {nativeRewards, nativeRewardGroups, nativeTolls} from '../data/economy-map.mjs';
import {courseTolls} from './course-tolls.mjs';
import {recordCurrencyAchievements} from './achievements.mjs';
import {mulZAssistance} from '../content/types/mulz-assistance.mjs';
import {fsPaidHints} from '../content/logic/fs-paid-hints.mjs';
import {ttPaidHints} from '../content/types/tt-paid-hints.mjs';
import {lessonHint,priceWorkedHint,priorHintGates,workedHintLevels} from '../content/lesson-hint-prices.mjs';
import {hasProofTool} from './proof-unlocks.mjs';

const prices = new Map(nativeTolls.map(gate=>[gate.sourceLine,gate]));
const integerConstruction=mulZAssistance.line, integerEntrance=prices.get(1241);
export const workedHints=[...fsPaidHints,...ttPaidHints].map(priceWorkedHint);
const paidSteps=new Map(workedHints.map(hint=>[hint.line,workedHintLevels(hint)]));
paidSteps.set(integerConstruction,mulZAssistance.levels);
const hintTolls=new Set(courseTolls.flatMap(g=>g.hintFor||[]));
export const hintStepsFor=q=>paidSteps.get(q?.sourceLine)??(hintTolls.has(q?.sourceLine)?[]:lessonHint(q));
const hintFlag=(id,level,part=false)=>(part?'[set]learning-part:':'[set]learning-hint:')+id+':'+level;
function hintLevel(entries,q){
    const steps=hintStepsFor(q);
    if(q.sourceLine===integerConstruction&&owns(entries,integerEntrance))return steps.length;
    if(owns(entries,prices.get(priorHintGates.get(q.sourceLine))))return steps.length;
    if(steps[0]?.part&&entries.includes(hintFlag(q.id,1)))return steps.length;
    return steps.filter((step,i)=>entries.includes(hintFlag(q.id,i+1,step.part))).length;
}
export function buyHintStep(global,mode,q,level){
    const steps=hintStepsFor(q);
    if(!Number.isInteger(level)||level<1||level>steps.length)throw new Error('找不到这一级提示。');
    const current=hintLevel(global[0],q);
    if(mode==='creative'||level<=current)return false;
    if(level!==current+1)throw new Error('请先阅读上一级提示。');
    const {cost}=steps[level-1];
    if(global[1]<cost)throw new Error('推理素不足，还差 '+(cost-global[1])+' µg。');
    record(global[0],hintFlag(q.id,level,steps[level-1].part));
    if(steps[0].part&&level===steps.length)record(global[0],hintFlag(q.id,1));
    if(q.sourceLine===integerConstruction&&level===steps.length){record(global[0],integerEntrance.id);global[3]++;}
    if(steps[level-1].nativeHint){record(global[0],prices.get(steps[level-1].nativeHint).id);global[3]++;}
    recordPayment(global,-cost);
    return true;
}
export const tolls = courseTolls.map(route=>{
    const price=prices.get(route.sourceLine);
    if(!price)throw new Error('Missing native toll at '+route.sourceLine);
    if(route.hintCost!==undefined&&(!route.hint||!Number.isSafeInteger(route.hintCost)||route.hintCost<=0||route.hintCost>price.cost))
        throw new Error('Invalid hint price at '+route.sourceLine);
    return {lines:[],grants:[],...price,...route,nativeCost:price.cost,cost:route.hintCost??price.cost};
});
const entrances = new Map();
for(const gate of tolls)for(const line of gate.lines){
    if(!entrances.has(line))entrances.set(line,[]);
    entrances.get(line).push(gate);
}
export const tollsFor=q=>entrances.get(q?.sourceLine)??[];
export const tollFor=q=>tollsFor(q)[0]??null;
export const feeKind=gate=>gate.hint?'选读提示':gate.lines.length?'练习入口':'工具与公理';
// Prefer exercises from the current chapter in a useful price range. A single
// affordable top-up comes before several small ones or a late-game jackpot.
export function compareFunding(a,b,gap){
    const band=n=>n>=gap/4&&n<=gap*4;
    const distance=n=>Math.max(n/gap,gap/n);
    return Number(band(b.amount))-Number(band(a.amount))||
        Number(b.sameChapter)-Number(a.sameChapter)||
        (band(a.amount)&&band(b.amount)?Number(b.amount>=gap)-Number(a.amount>=gap):0)||
        distance(a.amount)-distance(b.amount)||b.amount-a.amount;
}
export function rewardFor(q,claimed=[]) {
    const coins=(nativeRewards.get(q?.sourceLine) || []).filter(coin=>!owns(claimed,coin));
    if(!coins.length)return null;
    return {id:coins[0].id, amount:coins.reduce((sum,coin)=>sum+coin.amount,0), coins};
}

const waiver = gate => '[set]learning-waiver:' + gate.id;
const issued = tool => '[set]learning-issued:' + tool;
const bookReceipt = gate => '[set]book-hint:'+gate.sourceLine;
const paidFor = (entries,gate) => owns(entries,gate)||entries.includes(bookReceipt(gate));
const owns = (entries, tile) => !!tile && (entries.includes(tile.id) || entries.includes(tile.hash));
const record = (entries, flag) => { if (!entries.includes(flag)) entries.push(flag); };

export function recognizeLegacyAccess(entries, tasks, rewards) {
    const passedLines = new Set(entries.map(id=>tasks.get(id)?.sourceLine).filter(Boolean));
    // The earlier book sold the full induction explanation under the native 642 receipt.
    // A raw receipt cannot tell that purchase apart from the original first hint.
    for(const [whole,other] of [[629,625],[642,638]]){
        const gate=prices.get(whole);
        if(owns(entries,gate)&&!entries.includes(bookReceipt(gate)))record(entries,waiver(prices.get(other)));
    }
    if (entries.includes(waiver(prices.get(642)))) record(entries,waiver(prices.get(638)));
    for (const gate of tolls) {
        if (paidFor(entries,gate) || entries.includes(waiver(gate))) continue;
        const mergedLesson=gate.hintFor?.some(line=>owns(entries,prices.get(priorHintGates.get(line))));
        if (mergedLesson || gate.legacyEntrances?.some(line=>owns(entries,prices.get(line))) ||
            [...gate.lines,...(gate.legacyProofs||[])].some(line=>passedLines.has(line)) ||
            gate.grants.length && gate.grants.every(tool=>owns(entries,rewards.get(tool))&&!entries.includes(issued(tool)))) {
            record(entries,waiver(gate));
        }
    }
}
export function account(global, rewards, tasks) {
    const entries = global[0];
    const hintLevels={};
    for(const key of entries){
        const match=key.match(/^\[set\]learning-(hint|part):(.+):([1-3])$/);
        if(!match)continue;
        const [,kind,id,level]=match,steps=paidSteps.get(tasks?.get(id)?.sourceLine);
        const entitlement=kind==='hint'&&steps?.[0].part?steps.length:Number(level);
        hintLevels[id]=Math.max(hintLevels[id]||0,entitlement);
    }
    if(tasks&&owns(entries,integerEntrance)){
        const q=Array.from(tasks.values()).find(item=>item.sourceLine===integerConstruction);
        if(q)hintLevels[q.id]=mulZAssistance.levels.length;
    }
    const claimed = entries.map(id => rewards.get(id)).filter(tile => tile && /^获取[\d.]+(?:µg|mg|g|kg)推理素$/.test(tile.title));
    const legacyHintLessons=[];
    if(tasks)for(const [line,gate] of priorHintGates)if(owns(entries,prices.get(gate))){
        const q=Array.from(tasks.values()).find(item=>item.sourceLine===line);
        if(q){legacyHintLessons.push(q.id);if(hintStepsFor(q).length)hintLevels[q.id]=hintStepsFor(q).length;}
    }
    return {
        amount:global[1], spent:global[2],hintLevels,legacyHintLessons,
        paidTolls:tolls.filter(gate => paidFor(entries,gate)).map(gate => gate.id),
        waivedTolls:tolls.filter(gate => !paidFor(entries,gate) && entries.includes(waiver(gate))).map(gate => gate.id),
        claimedRewards:[...new Set(claimed.map(tile => tile.id))],
    };
}
export function canEnter(global, mode, gate) {
    return !gate || mode === 'creative' || paidFor(global[0],gate) || global[0].includes(waiver(gate));
}
function recordPayment(global, amount, trackAchievements=true) {
    global[1] += amount;
    if (amount < 0) global[2] -= amount;
    if(trackAchievements) recordCurrencyAchievements(global[0],amount>0,amount<0,global[1]+global[2]);
}
export function buyToll(global, mode, id, rewards, tasks) {
    const gate = tolls.find(gate => gate.id === id);
    if (!gate) throw new Error('找不到这道收费门。');
    if (canEnter(global,mode,gate)) return false;
    const passedLines = new Set(global[0].map(key=>tasks?.get(key)?.sourceLine).filter(Boolean));
    if (gate.requires && !hasProofTool(gate.requires,id=>owns(global[0],rewards.get(id)))) {
        throw new Error('请先取得 '+gate.requires+'，再开通「'+gate.title+'」。');
    }
    if (gate.after?.some(line=>!passedLines.has(line))) {
        throw new Error('请先完成「'+gate.title+'」的前置练习。');
    }
    if (global[1] < gate.cost) throw new Error('推理素不足，还差 '+(gate.cost - global[1])+' µg。');
    if(gate.cost===gate.nativeCost){
        record(global[0],gate.id);
        global[3]++;
    }
    if(gate.bookReceipt||gate.cost!==gate.nativeCost)record(global[0],bookReceipt(gate));
    recordPayment(global,-gate.cost);
    return true;
}
export function collectReward(global, q, trackAchievements=true) {
    const entries=global[0];
    const coins=rewardFor(q,entries)?.coins || [];
    for(const group of nativeRewardGroups){
        if(!group.lines.includes(q.sourceLine)||owns(entries,group))continue;
        // An early native save can have collected a key before unlocking gate demolition.
        if(owns(entries,group.key)||group.tasks.every(task=>owns(entries,task)||owns(entries,task.key)))coins.push(group);
    }
    for(const coin of coins){
        entries.push(coin.id);
        recordPayment(global,coin.amount,trackAchievements);
    }
}
