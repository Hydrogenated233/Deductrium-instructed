// node tools/build/compare-v2-questions.mjs [path/to/deductrium-2.0] [--write]
// Use the loaders' final tiles so paths which overwrite another tile are resolved.
import assert from 'node:assert/strict';
import { readFile, writeFile } from 'node:fs/promises';
import { resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { Polygon } from '../../original/deductrium-20261212/deductrium-main/js/hy/tiling.js';
import { initMap as initOld, blockMap as oldMap } from '../../original/deductrium-20261212/deductrium-main/js/hy/maploader.js';
import { mapData } from '../../original/deductrium-20261212/deductrium-main/js/hy/map.js';
import { ASTParser } from '../../original/deductrium-20261212/deductrium-main/js/fs/astparser.js';
import { mapLine } from './map-lines.mjs';

const args = process.argv.slice(2);
const write = args.at(-1) === '--write';
if (write) args.pop();
if (args.length > 1 || args[0]?.startsWith('--')) throw new Error('用法：node tools/build/compare-v2-questions.mjs [2.0 源码目录] [--write]');
const source = args[0] ?? fileURLToPath(new URL('../../original/deductrium-2.0-main/', import.meta.url));
const load = file => import(pathToFileURL(resolve(source, 'js', file)));
const { Polygon: NewPolygon } = await load('hy/tiling.js');
const { initMap, blockMap } = await load('hy/maploader.js');
const { HSParser } = await load('hs/core/parser.js');
const { NodeType } = await load('asttype.js');
initOld(new Polygon(6, 4));
const log = console.log;
try { console.log = () => {}; initMap(new NewPolygon(6, 4)); }
finally { console.log = log; }

const compact = text => text.replaceAll('\n', '').trim();
const catalog = JSON.parse(await readFile(new URL('../../guided/data/catalog.json', import.meta.url), 'utf8'));
const before = new Map(catalog.map(q => [q.hash, q]));
const lines = mapData.split('\n');
const originalGates = [...oldMap].filter(([, tile]) => tile.type === 2 && /\n#(p|d|t|t:=)$/.test(tile.text));
assert.equal(originalGates.length, 594, '新版 1.0 地图题数已变');
assert.deepEqual(new Set(before.keys()), new Set(originalGates.map(([hash]) => hash)), '题库未覆盖全部题位');
for (const key of ['hash', 'id', 'sourceLine']) {
    assert.equal(new Set(catalog.map(q => q[key])).size, catalog.length, '题库字段重复 ' + key);
}
const after = new Map();
for (const [hash, tile] of blockMap) {
    if (tile.type !== 2) continue;
    const text = typeof tile.text === 'string' ? tile.text : tile.text?.zh;
    // Some definition gates are marked only in the bilingual text.
    const key = ['p', 'd', 't', 'td'].find(kind => tile.data?.[kind]);
    const definition = text?.endsWith('\n#t:=');
    if (!key && !definition) continue;
    const kind = definition || key === 'td' ? 't:=' : key;
    after.set(hash, {kind, name: tile.name ?? null, target: compact(definition ? text.slice(0, -5) : text)});
}

const added = [...after.keys()].filter(key => !before.has(key));
// The inserted 1.0 branch uses stable book numbers, not physical map lines.
const removed = catalog.filter(q => !after.has(q.hash)).map(q => q.sourceLine);
import {courseTarget} from './number-corrections.mjs';
const v1Only = catalog.filter(q => q.sourceLine >= 2782 && q.sourceLine <= 2855);
function counts(rows) {
    const result = {p: 0, d: 0, t: 0, 't:=': 0};
    for (const q of rows.values()) result[q.kind]++;
    return result;
}
// Compare syntax trees, so parentheses and operator precedence count. Keep
// implicit side conditions when checking old formulas turned into new rules.
const symbols = { '∨':'|', '\\/':'|', '/\\':'&', '\\a':'V', '\\e':'E', '\\e!':'E!', '\\c':'<', '\\d':'/|',
    '\\u':'U', '\\i':'I', '\\x':'X', '\\\\':'\\', '\\<=':'<=', '\\>=':'>=', 'ℕ':'N', 'ℤ':'Z', 'ω':'omega',
    pr1:'Pr1', pr2:'Pr2', pow:'Pow', '()':'(' };
function oldShape(node, lifted) {
    const children = (node.nodes || []).map(child => oldShape(child, lifted));
    if (node.name === '#nf' && lifted) {
        const condition = ['#nf', ...children];
        lifted.set(JSON.stringify(condition), condition);
        return children[0];
    }
    if (node.type === 'meta') return ['⊢', ...children[0].slice(1), ...children[1].slice(1)];
    return [node.name, ...children];
}
function newShape(node) {
    const children = node.nodes.map(newShape);
    if (node.type === NodeType.RULE) return ['⊢', ...children];
    if (node.type === NodeType.SEP) return ['{|', ...children];
    if (node.type === NodeType.ASSERT && node.name === 'nf' && !node.nodes[2].nodes.length)
        return ['#nf', children[0], ...children[1].slice(1)];
    if (node.type === NodeType.SB && !node.nodes[3].nodes.length) return ['#rp', ...children.slice(0,3)];
    if (node.type === NodeType.FN && node.name === '{}') return ['{', ...children];
    if (node.type === NodeType.ATOM_WFF && /^[A-Z]$/.test(node.name)) return [node.name.toLowerCase()];
    return [symbols[node.name] || node.name, ...children];
}
const changes = [], nameChanges = [], typeChanges = [], structureChanges = [], hsTargets = {};
for (const [hash, q] of before) {
    const oldTile = oldMap.get(hash);
    assert(oldTile?.type === 2 && oldTile.text.endsWith('\n#' + q.kind) && (oldTile.name ?? null) === q.name, '教材与原地图不匹配 ' + q.sourceLine);
    const row = lines[mapLine(q.sourceLine) - 1]?.match(/^[^@|#$O]*#\s*(.*)$/);
    const label = q.name ? '[[' + q.name + ']]' : '';
    assert.equal(row?.[1], label + oldTile.text.replaceAll('\n', '[n]'), '题号与原地图行不匹配 ' + q.sourceLine);
    // 763 acquired an anchor in 1.0. Existing saves still identify it by hash.
    const renamed = q.sourceLine === 763;
    if (renamed) assert.equal(q.name, 'Z299', '763 应保留新版地图锚点');
    assert.equal(q.id, renamed ? hash : q.name ?? hash, '教材题目 ID 已变 ' + q.sourceLine);
    const statement = oldTile.text.slice(0, oldTile.text.lastIndexOf('\n#')).trim();
    if (q.kind === 't:=') assert.equal(q.statement, statement, '具名定义题面已变 ' + q.sourceLine);
    const originalTarget = compact(statement);
    const hs = q.kind === 'p' || q.kind === 'd';
    const rawTarget = hs ? originalTarget.replaceAll('||','|') : originalTarget;
    assert.equal(q.target, courseTarget(q.sourceLine,rawTarget), '教材题面已变 ' + q.sourceLine);
    const v2 = after.get(hash);
    const originalAst = hs ? new ASTParser().parse(rawTarget) : null;
    if (!v2) continue;
    assert.equal(v2.name, renamed ? null : q.name, '2.0 地图名称已变 ' + q.sourceLine);
    if (renamed) nameChanges.push(q.sourceLine);
    if (q.kind !== v2.kind) {
        assert(q.kind === 'p' && v2.kind === 'd', '未预期的题型变化 ' + q.sourceLine);
        changes.push(q.sourceLine);
    }
    if (hs) {
        const parser = new HSParser();
        const ast = parser.parse(v2.target, v2.kind === 'p' ? 'wff' : 'rule');
        assert(ast && parser.token === undefined, '无法完整解析 ' + q.sourceLine);
        const conditions = q.kind !== v2.kind ? new Map() : null;
        const old = oldShape(originalAst, conditions);
        if (conditions) assert(conditions.size, '改为规则题却没有 #nf 条件 ' + q.sourceLine);
        const expected = conditions ? ['⊢', ...conditions.values(), old] : old;
        if (JSON.stringify(expected) !== JSON.stringify(newShape(ast))) structureChanges.push(q.sourceLine);
        hsTargets[q.sourceLine] = v2.target;
    } else if (q.target !== v2.target) typeChanges.push(q.sourceLine);
}
console.log(JSON.stringify({original: counts(before), upstream: counts(after), shared: before.size - removed.length,
    added, removed, nameChanged: nameChanges, kindChanged: changes, hsStructureChanged: structureChanges, typeTextChanged: typeChanges}, null, 2));
assert.deepEqual(counts(v1Only), {p: 24, d: 16, t: 0, 't:=': 0}, '新版 1.0 独有题目范围已变');
assert.deepEqual(removed, v1Only.map(q => q.sourceLine), '2.0 缺少的题目与新版 1.0 新增题目不符');
assert.deepEqual(added, [], '2.0 出现额外题位');
assert.deepEqual(nameChanges, [763], '应仅有 763 在新版 1.0 增加 Z299 名称');
assert.equal(changes.length, 10, '命题转规则的题数已变');
assert.deepEqual(structureChanges, [], '共有推理题的条件或目标已变');
assert.deepEqual(typeChanges, [], '共有类型题的题面已变');
const file = new URL('../../guided/data/hs-targets-v2.json', import.meta.url);
if (write) {
    await writeFile(file, JSON.stringify(hsTargets, null, 2) + '\n');
} else {
    assert.deepEqual(JSON.parse(await readFile(file, 'utf8')), hsTargets, '已收录的推理题面与上游不同');
}
