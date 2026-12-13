// Run with Node 22+ from any directory. Geometry is used only while compiling the book.
import { readFile, writeFile, mkdir } from 'node:fs/promises';
import { Polygon } from '../../original/deductrium-20261212/deductrium-main/js/hy/tiling.js';
import { initMap, blockMap, nameMap } from '../../original/deductrium-20261212/deductrium-main/js/hy/maploader.js';
import { mapData } from '../../original/deductrium-20261212/deductrium-main/js/hy/map.js';
import { groupSpecs } from '../../guided/content/curriculum.mjs';
import {bookLine} from './map-lines.mjs';

const dir = new URL('../../guided/data/', import.meta.url);
const lines = new Map();
for (const [index, raw] of mapData.split('\n').entries()) {
    const row = raw.trimStart();
    if (!row || row.startsWith('//')) continue;
    const m = row.match(/^[^@|#$O]*([@|#$O])\s*(?:\[\[([^\]]+)\]\])?(.*)$/);
    if (!m) continue;
    const key = JSON.stringify([m[1], m[2] || '', m[3].replaceAll('[n]', '\n')]);
    if (!lines.has(key)) lines.set(key, []);
    lines.get(key).push(bookLine(index + 1));
}
const polygon = new Polygon(6, 4);
initMap(polygon);
import {courseTarget} from './number-corrections.mjs';
const lessonTitles = new Map([
    ['dZ+','解锁整数加法与减法'],['dZop','解锁整数计算和数对、自然数次序引理'],
    ['dQ','解锁分数等价类和有理数集 Q'],['dQop1','解锁有理数加减法'],
    ['dR','解锁戴德金分割和实数集 R'],['dRn','解锁实数常量，例如 dR3 展开 3r'],
    ['dCauchy2R','解锁单调不减的条件与数列对应的下集']
]);
const catalog = [], rewards = [];
for (const [hash, tile] of blockMap) {
    if (![2, 3].includes(tile.type)) continue;
    const {name, text} = tile;
    const key = JSON.stringify([tile.type === 2 ? '#' : '$', name || '', text]);
    const sourceLine = lines.get(key)?.shift();
    const info = {id: name === 'Z299' ? hash : name || hash, hash, name: name || null, sourceLine};
    if (tile.type === 3) {
        if(sourceLine===2817 && !name && text.includes('Q2R')) info.id=info.name='dQ2R';
        rewards.push({...info, title: lessonTitles.get(info.name)??text.replaceAll('\n', ' ')});
        continue;
    }
    const match = text.match(/\n#(p|d|t|t:=)$/);
    if (!match) continue;
    if (!sourceLine) throw new Error('Missing original line for ' + info.id);
    const statement = text.slice(0, match.index).trim();
    let target = statement.replaceAll('\n', '');
    if (['p','d'].includes(match[1])) target = target.replaceAll('||', '|');
    const entry = {...info, kind: match[1], target:courseTarget(sourceLine,target)};
    if (match[1] === 't:=') entry.statement = statement;
    catalog.push(entry);
}
if (catalog.length !== 594 || new Set(catalog.map(x => x.id)).size !== 594) {
    throw new Error('Unexpected gate count or duplicate identifiers');
}
await mkdir(dir, {recursive:true});
for (const [name, rows] of [['catalog',catalog], ['rewards',rewards]]) {
    await writeFile(new URL(name+'.json',dir), JSON.stringify(rows.sort((a,b)=>a.sourceLine-b.sourceLine),null,2)+'\n');
}

// Money tiles often have identical captions. Resolve the original path commands
// to identify the actual tile on a proof branch, including overwritten tiles.
const lineAt = new Map(), names = new Map(), pathAt = new Map();
let previous = [];
for (const [index, raw] of mapData.split('\n').entries()) {
    const row = raw.trimStart();
    if (!row || row.startsWith('//')) continue;
    const [, anchor, path, name] = row.match(/^(?::([^,]+),)?([^@|#$O]*)[@|#$O]\s*(?:\[\[([^\]]+)\]\])?/);
    let pos = [];
    if (anchor === '%' || anchor === '%*') pos = [...previous];
    else if (anchor) pos = (names.get(anchor) ?? nameMap.get(anchor)).split(',').map(Number);
    const route = [pos.join(',')];
    for (const dir of path.split(/[,;]/).filter(Boolean)) {
        polygon.getNeighborAndDir(pos, Number(dir), false);
        route.push(pos.join(','));
        if (path.includes(';')) lineAt.set(pos.join(','), bookLine(index + 1));
    }
    lineAt.set(pos.join(','), bookLine(index + 1));
    pathAt.set(pos.join(','), route.slice(0,-1).reverse());
    if (name) names.set(name, pos.join(','));
    if (anchor !== '%*') previous = pos;
}
const qAt = new Map(catalog.map(q => [q.hash,q]));
const qAtLine = new Map(catalog.map(q => [q.sourceLine,q]));
const unit = {'µg':1, 'mg':1000, 'g':1e6, 'kg':1e9};
// Walk back along the author's actual branch, through intermediate signposts
// when needed. Map commands can cross exercises drawn later in the file.
function precedingProof(hash) {
    const visited = new Set();
    while (hash && !visited.has(hash)) {
        visited.add(hash);
        const route = pathAt.get(hash) || [];
        for (const step of route) {
            if (qAt.has(step)) return qAt.get(step);
            if (blockMap.get(step)?.type === 2) return null;
        }
        hash = route.at(-1);
    }
}
// Lobby, wager, post-macro reading tile, relief stations, impossible bounties,
// reading-room rebate and ordinal landmarks do not correspond to exercises.
const mapOnly = new Set([10,22,48,100,106,1376,1380,1700,1741,1756]);
const combinationLocks = new Map([
    [622,{lines:[542,609,613,616,618],key:'del-pn'}],
    [695,{lines:[371,678,689],keys:['I1','I2','I3']}],
]);
const rewardKey = id => ({id,hash:nameMap.get(id)});
const awards = new Map(), groups = [];
for (const r of rewards) {
    const match = r.title.match(/^获取([\d.]+)(µg|mg|g|kg)推理素$/);
    const line = lineAt.get(r.hash);
    if (!match || mapOnly.has(line)) continue;
    const coin = {id:r.id, ...(r.hash !== r.id ? {hash:r.hash} : {}), amount:Number(match[1]) * unit[match[2]], sourceLine:line};
    if (combinationLocks.has(line)) {
        const {lines,key,keys} = combinationLocks.get(line);
        const tasks = lines.map((n,i) => {
            const {id,hash} = qAtLine.get(n);
            return {id,hash,...(keys ? {key:rewardKey(keys[i])} : {})};
        });
        groups.push({...coin,lines,tasks,...(key ? {key:rewardKey(key)} : {})});
        continue;
    }
    // The opening teaching route moves the first practice coin to the
    // completion of a>a, so its fee is available before recording a macro.
    const q = line === 39 ? qAtLine.get(37) : precedingProof(r.hash);
    if (!q) throw Error('No proof behind native coin at line '+line);
    if (!awards.has(q.sourceLine)) awards.set(q.sourceLine, []);
    awards.get(q.sourceLine).push(coin);
}
const nativeTolls = [];
for (const [hash, tile] of blockMap) {
    if (tile.type !== 2) continue;
    // game.js charges mct2mdt in a separate branch, after checking for mct.
    const special = tile.name === 'mct2mdt';
    if (!special && !tile.text.startsWith('通过此门需消耗推理素')) continue;
    const match = tile.text.match(/消耗推理素([\d.]+)(µg|mg|kg|g)$/);
    const sourceLine = lineAt.get(hash);
    if (!match || !sourceLine) throw new Error('Cannot identify native toll at ' + hash);
    const cost = Number(match[1]) * unit[match[2]];
    if (!Number.isSafeInteger(cost) || cost <= 0 || (special && cost !== 20)) throw new Error('Invalid toll at ' + sourceLine);
    nativeTolls.push({id:tile.name || hash, hash, sourceLine, cost, ...(special ? {requires:'mct'} : {})});
}
nativeTolls.sort((a,b)=>a.sourceLine-b.sourceLine);
if (awards.get(37)?.[0].amount !== 1) throw new Error('Opening proof reward changed');
const entries = [...awards].sort((a,b)=>a[0]-b[0]).map(([line,coins])=>[line,coins.sort((a,b)=>a.sourceLine-b.sourceLine)]);
const sectionLines = Object.fromEntries(['logic-macro','logic-neg','sets-pairs'].map(section =>
    [section, groupSpecs[section].flatMap(group=>group.lines)]));
const gameSource = await readFile(new URL('../../original/deductrium-20261212/deductrium-main/src/game.ts',import.meta.url),'utf8');
const achievements = JSON.parse(gameSource.match(/achievementsTable = (\{[\s\S]*?\n\s*\});/)[1]);
const originalHtml = await readFile(new URL('../../original/deductrium-20261212/deductrium-main/index.html',import.meta.url),'utf8');
const wall = originalHtml.split('<div id="ach">')[1].split('<div id="creer"')[0];
const achievementRows = wall.split(/<div class="achievement(?: locked)?">/).slice(1).map(row =>
    [...row.matchAll(/<div>([^<]+)<\/div>/g)].map(match =>
        match[1].replaceAll('&lt;', '<').replaceAll('&gt;', '>').replaceAll('&amp;', '&')));
if (achievementRows.length !== 16 || achievementRows.some(row => row.length !== 6)) throw Error('Original achievement wall changed');
await writeFile(new URL('economy-map.mjs',dir),
    '// Generated from the original map by tools/build/build-catalog.mjs.\n'+
    'export const nativeTolls = '+JSON.stringify(nativeTolls,null,2)+';\n'+
    'export const sectionLines = '+JSON.stringify(sectionLines)+';\n'+
    'export const nativeAchievements = '+JSON.stringify(achievements,null,2)+';\n'+
    'export const achievementRows = [\n'+achievementRows.map(row=>'    '+JSON.stringify(row)).join(',\n')+'\n];\n'+
    'export const nativeRewardGroups = '+JSON.stringify(groups.sort((a,b)=>a.sourceLine-b.sourceLine))+';\n'+
    'export const nativeRewards = new Map([\n'+entries.map(entry=>'    '+JSON.stringify(entry)).join(',\n')+'\n]);\n');
