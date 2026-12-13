import {achievementRows as nativeRows,nativeAchievements} from '../data/economy-map.mjs';

// The three course-specific cells retain their original positions. An old
// award counts once, without claiming that the corresponding proof was done.
const omega='构造自然数集 ω';
const countable='ω 与 ω∪{ω} 等势';
export const criticalMass=450e6; // µg
const critical='临界质量（累计获得 '+criticalMass/1e6+' g 推理素）';
const replacements=new Map([
    ['ω^ω',omega],['ω^ω^ω^ω',countable],['临界质量（累计获50.1kg推理素）',critical]
]);
const previous=new Map([...replacements].map(([old,name])=>[name,old]));
const proofAwards=new Map([[1711,omega],[649,countable]]);
export const achievementRows=nativeRows.map(row=>row.map(name=>replacements.get(name)??name));

// The legacy game can reconstruct only its own awards. The guided workbench
// can recover all three from passed gates and total income on the next import.
export function legacyAchievementEntries(entries){
    return entries.filter(flag=>!flag.startsWith('[ach]')||!previous.has(flag.slice(5)));
}

// The map awards an S² achievement for which the original wall has no cell.
const wall = new Set(achievementRows.flat());
export const unlistedAchievements = [...new Set(Object.values(nativeAchievements))].filter(name => !wall.has(name));
const known = new Set([...wall,...unlistedAchievements]);
const milestones = [
    [40,'素食主义者（累计获40µg推理素）'], [1000,'加大剂量（累计获1mg推理素）'],
    [1e6,'致死剂量（累计获1g推理素）'], [criticalMass,critical],
];
const axioms = ['aUnion','aPair','aInf','aPow','aSep','aExt','aRepl','aReg','aChoice'];

export function earnedAchievements(entries) {
    const earned = new Set();
    for (const entry of entries) {
        if (!entry.startsWith('[ach]')) continue;
        const key=entry.slice(5),name=replacements.get(key)??key;
        if (known.has(name)) earned.add(name);
    }
    return [...earned];
}
function award(entries,name) {
    if (previous.has(name) && entries.includes('[ach]'+previous.get(name))) return;
    const flag = '[ach]'+name;
    if (!entries.includes(flag)) entries.push(flag);
}
export function recordAchievement(entries,id,proofLine) {
    if (proofAwards.has(proofLine)) award(entries,proofAwards.get(proofLine));
    if (Object.hasOwn(nativeAchievements,id)) award(entries,nativeAchievements[id]);
}
export function recordZFC(entries,hasAxiom) {
    if (axioms.every(hasAxiom)) award(entries,'集齐所有ZFC公理');
}
export function recordCurrencyAchievements(entries,earned,spent,total) {
    if (spent) award(entries,'第一次消费');
    if (earned) award(entries,'吃素啦');
    for (const [threshold,name] of milestones) if (total >= threshold) award(entries,name);
}

// Older notebooks saved some completed gates or collected tools without their
// [ach] entry. A gate ID (or its native hash) is evidence of passing the gate.
// A proof found in the current workspace and an ordinal shortcut are not.
export function recoverAchievements(global,tasks,rewards) {
    const entries=global[0],tools=new Set();
    for(const flag of [...entries]){
        const reward=rewards.get(flag);
        if(reward) tools.add(reward.id);
        const tile=reward||tasks.get(flag);
        if(tile) recordAchievement(entries,tile.id,reward?undefined:tile.sourceLine);
    }
    recordZFC(entries,id=>tools.has(id));
    const total=global[1]+global[2];
    recordCurrencyAchievements(entries,total>0,global[2]>0,total);
}

// Collect the native reward beyond each mathematical gate, including the
// natural-number definitions reached after reconstructing all five Peano axioms.
export function mathematicalRewardsAfter(q,passed) {
    if(q.sourceLine===403) return ['mnt'];
    if(q.sourceLine===653) return ['delAl'];
    const peano=['.pn1','.pn2','.pn3','.pn4','.pn5'];
    if(peano.includes(q.id)&&peano.every(id=>passed.has(id))) return ['del-pn','dSd0'];
    return [];
}
