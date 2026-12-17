import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {theoremPacks,packsFor} from '../../guided/course/pack-access.mjs';
import {walkthroughPacksFor} from '../../guided/content/logic/theorem-packs.mjs';
import {tolls,buyToll} from '../../guided/course/economy.mjs';
import {unlocksAfter} from '../../guided/course/proof-unlocks.mjs';
import {toolsFor} from '../fixtures/proof-fixture-tools.mjs';
import {Unlocks} from '../../guided/engine/unlocks.js';
import {context, replay} from '../fixtures/fs-fixtures.mjs';

const load = async name => JSON.parse(await readFile(new URL('../../guided/data/' + name + '.json', import.meta.url), 'utf8'));
const [catalog, rewards] = await Promise.all([load('catalog'), load('rewards')]);
const byId = new Map(catalog.map(q => [q.id, q]));
const ids = theoremPacks.map(pack => pack.id);
const expectedRoutes={'.prop':208,'.1st':397,'.zfc':505,'kit+*':722};
assert.deepEqual(new Set(rewards.filter(r => r.title.includes('礼包')).map(r => r.id)), new Set(ids));

for (const q of catalog) {
    const tools = toolsFor(q);
    assert(!ids.some(id => tools.includes(id)), 'Selecting a task supplied a pack: ' + q.id);
    assert(walkthroughPacksFor(q).every(id => ids.includes(id)));
}

const opening = byId.get('aa');
assert(!unlocksAfter(opening,new Set([opening.sourceLine])).some(tool=>ids.includes(tool)));
for (const pack of theoremPacks) {
    assert.equal(rewards.find(r => r.name === pack.id)?.sourceLine, pack.sourceLine);
    assert.equal(pack.line,expectedRoutes[pack.id]);
    const sourceLine=pack.line;
    const q=catalog.find(q=>q.sourceLine===sourceLine),gateId=q.id;
    assert.deepEqual(packsFor(q),[pack]);
    const gate=tolls.find(g=>g.grants.includes(pack.id));
    assert.equal(pack.fee,gate);
    if(gate)assert.equal(pack.title,gate.title);
    const earned=unlocksAfter(byId.get(gateId),new Set([sourceLine]));
    if(gate){
        assert(['.zfc','kit+*'].includes(pack.id));
        assert(!earned.includes(pack.id));
        assert.deepEqual(gate.after,[sourceLine]);
        const global=[[],5000,0,0], rewardsById=new Map(rewards.map(r=>[r.id,r]));
        assert.throws(()=>buyToll(global,'survival',gate.id,rewardsById,byId));
        global[0].push(gateId);
        assert.equal(buyToll(global,'survival',gate.id,rewardsById,byId),true);
        assert.equal(global[1],0);
        assert.equal(global[2],5000);
        assert.equal(buyToll(global,'survival',gate.id,rewardsById,byId),false);
    }else assert(earned.includes(pack.id));
    const gui = context(opening);
    const u = new Unlocks();
    Object.assign(u, {fsGui:gui, rewards:[]});
    const axiomIds = Object.values(pack.requires);
    for (const axiom of axiomIds) { u.rewards.push(axiom); u.grant(axiom); }
    const before = new Set(gui.deductions);
    u.rewards.push(pack.id);
    u.grant(pack.id);
    const gained = gui.deductions.filter(rule => !before.has(rule));
    assert.deepEqual(new Set(gained), new Set(pack.rules));
    for (const rule of pack.rules) assert(gui.getDeduction(rule), rule);
}

// Verify both arrival orders in one save. Only the simplified form of each
// independently acquired axiom should appear, even when the pack came first.
const zfc = theoremPacks.find(p => p.id === '.zfc');
const gui = context(opening), u = new Unlocks();
const ledger = ['aExt'];
Object.assign(u, {fsGui:gui, rewards:ledger});
u.grant('aExt');
ledger.push(zfc.id);
u.grant(zfc.id);
assert.deepEqual(gui.deductions.filter(r => zfc.rules.includes(r)), ['.aext']);
for (const [rule, axiom] of Object.entries(zfc.requires)) {
    if (axiom === 'aExt') continue;
    assert(!gui.getDeduction(rule));
    ledger.push(axiom);
    u.grant(axiom);
    assert(gui.getDeduction(rule));
}
assert.equal(gui.deductions.filter(rule => zfc.rules.includes(rule)).length, 9);

// Collecting an overlapping pack must preserve the folder that already
// contains one of its rules. A stored native tile hash is also a valid receipt.
const organized = context(opening), incoming = new Unlocks();
const header = count => '< f >My rules::'+count+'::pack-test::+';
organized.deductions = [header(2),'.i','aPair','mp'];
const rewardTiles = new Map(rewards.map(tile => [tile.id,tile]));
Object.assign(incoming,{fsGui:organized,rewardTiles,rewards:[rewardTiles.get('.zfc').hash]});
incoming.grant('.prop');
assert.deepEqual(organized.deductions.slice(0,4),[header(2),'.i','aPair','mp']);
incoming.grant('.zfc');
assert.deepEqual(organized.deductions.slice(0,5),[header(3),'.i','aPair','.apair','mp']);
incoming.grant('aPow');
assert(organized.deductions.includes('.apow'));
const previous = [...organized.deductions];
for (const id of ['.prop','.zfc','aPow']) incoming.grant(id);
assert.deepEqual(organized.deductions,previous);

// Check the two displayed pack-earning proofs using only prior packages.
const examples = await load('milestones'), acquired=[];
const byLine = new Map(catalog.map(q => [q.sourceLine, q]));
for (const line of [208,397]) {
    const q=byLine.get(line);
    replay(q,examples[line],acquired);
    acquired.push(...unlocksAfter(q,new Set([line])).filter(tool=>ids.includes(tool)));
}
assert.deepEqual(acquired,['.prop','.1st']);
console.log('Verified 2 proved and 2 purchased packs, native rule contents, and incremental ZFC unlocks.');
