import {achievementRows,nativeAchievements} from '../data/economy-map.mjs';
export {achievementRows};

// The map awards an S² achievement for which the original wall has no cell.
const wall = new Set(achievementRows.flat());
export const unlistedAchievements = [...new Set(Object.values(nativeAchievements))].filter(name => !wall.has(name));
const known = new Set([...wall,...unlistedAchievements]);
const milestones = [
    [40,'素食主义者（累计获40µg推理素）'], [1000,'加大剂量（累计获1mg推理素）'],
    [1e6,'致死剂量（累计获1g推理素）'], [50.1e9,'临界质量（累计获50.1kg推理素）'],
];
const axioms = ['aUnion','aPair','aInf','aPow','aSep','aExt','aRepl','aReg','aChoice'];

export function earnedAchievements(entries) {
    const earned = new Set();
    for (const entry of entries) {
        if (entry.startsWith('[ach]') && known.has(entry.slice(5))) earned.add(entry.slice(5));
    }
    return [...earned];
}
function award(entries,name) {
    const flag = '[ach]'+name;
    if (!entries.includes(flag)) entries.push(flag);
}
export function recordAchievement(entries,id) {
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
        if(tile) recordAchievement(entries,tile.id);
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
