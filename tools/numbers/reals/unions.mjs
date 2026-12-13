import {ASTMgr} from '../../../guided/engine/fs/astmgr.js';
import {ASTParser} from '../../../guided/engine/fs/astparser.js';
import {context} from '../../fixtures/fs-fixtures.mjs';

const subset = ':d<,<<.<>1', asSubset = ':d<,<<.<>2';
const collect = ':.Vnf>,<<.<>1', distribute = ':.Vnf>,<<.<>2';
const eliminate = ':.V>nf,<<.<>1';
const modusTollens = ':<.a30,mp';
const upperBound = 'u@R&Vx:(x@a>x<=u)';

// Each row is checked before its index is returned to the proof builder.
function worksheets(q, tools) {
    const gui = context(q, tools, undefined, true), fs = gui.formalSystem;
    const parser = new ASTParser(), parts = [];
    const tight = node => parser.stringifyTight(node);
    function sheet(title, why, name, hyps, build) {
        fs.propositions = [];
        const commands = [], results = [];
        function d(rule, ...args) {
            const command = ['d', rule, ...args].join(' ');
            try {
                const deduction = gui.getDeduction(rule);
                if (!deduction) throw Error('规则未开放 ' + rule);
                const n = deduction.conditions.length;
                if (args.length !== n + deduction.replaceNames.length)
                    throw Error('前提或代入参数个数不符');
                const values = args.slice(n).map(s => parser.parse(s));
                const index = fs.deduct({deductionIdx: rule, conditionIdxs: args.slice(0, n), replaceValues: values});
                commands.push(command);
                results.push(tight(fs.propositions[index].value));
                return index;
            } catch (e) {
                throw Error(title + ' 第 ' + (commands.length + 1) + ' 行 ' + command + '\n' + e);
            }
        }
        const inputs = hyps.map(h => {
            if (!gui.unlockedHyp) throw Error('未开放假设');
            const index = fs.addHypothese(parser.parse(h));
            commands.push('hyp ' + h);
            results.push(tight(fs.propositions[index].value));
            return index;
        });
        build(d, ...inputs);
        if (name) {
            if (!gui.unlockedMacro || fs.deductions[name]) throw Error('无法录制 ' + name);
            fs.addMacro(name, '录制*');
            gui.addToDeductions(name);
            commands.push('m ' + name);
            results.push('录得 ' + tight(fs.deductions[name].value));
        }
        parts.push({title, why, commands, results, tools: parts.length ? [] : tools.map(t => [t])});
    }
    function finish() {
        if (!new ASTMgr().equal(fs.propositions.at(-1).value, parser.parse(q.target)))
            throw Error(q.sourceLine + ' 结论不符 ' + parts.at(-1).results.at(-1));
        return parts;
    }
    return {sheet, finish};
}

// Under the outer quantifiers, use the member itself as the witness for w.
function inclusion(d, ...vars) {
    const [member, point] = vars.slice(-2), v = 'v'.repeat(vars.length);
    const witness = d(v + '.Erp', ...vars, 'w@a&' + point + '@w', 'w', member);
    const union = d(v + ':dUnion,<.<>2', ...vars, 'w', 'a', point);
    const inside = d(v + '.&m1', d(v + '.t', witness, union));
    const outer = v.slice(1);
    return d(outer + 'c' + asSubset, d(outer + collect, inside));
}

function extensionality(d, left, right) {
    return d('<a4', d('<a4', d('.aext'), left), right);
}

function leastUpperBound(d, bound, contains) {
    const least = d('<a4', d('v>book2850Least', 'b'), bound);
    return d('mp', least, contains);
}

export function unionProof(q) {
    if (q.sourceLine !== 2849 && q.sourceLine !== 2850) return null;
    const tools = ['.prop', '.1st', 'mct', 'mdt', 'midt', 'mcmt', 'mvt', 'd<', 'dU'];
    if (q.sourceLine === 2849) {
        const {sheet, finish} = worksheets(q, tools);
        sheet('每个成员都包含在并集里',
            '任取 x@a 和 z@x。并集定义要求找一个含 z 的成员 w，取 w=x 即可。这个论证对任意集合族都成立，最后再添上题设的条件。',
            null, [], d => {
                const members = inclusion(d, 'a', 'x', 'z');
                d('v<a1', members, 'a@Pow(R)&~a={}');
            });
        return finish();
    }

    tools.push('macro', 'hyp', '1st', 'a7', 'a8', 'andor', 'aExt', '.zfc',
        'd{}', 'dPow', 'd{@|}', 'dsub', 'dR', 'dR<=');
    const {sheet, finish} = worksheets(q, tools);
    sheet('把实数的定义写成分割条件',
        'a@R 要求 a 属于 Pow(Q) 且满足 DdkCut(a)。把这两项分别展开，得到的等价式既能拆开已知实数的条件，也能在最后判定并集属于 R。',
        'book2850Real', [], d => {
            const def = d('v:dR,:a7,.=r@', 'a', 'a');
            const filter = d('vd{@|}', 'a', 'a', 'Pow(Q)', 'DdkCut(a)');
            const both = d('v.<>t', def, filter);
            const clauses = d('v.<>r&', d('vdPow', 'a', 'a', 'Q'), d('ddkCut'));
            d('v.<>t', both, clauses);
        });
    sheet('取出族中每个分割的性质',
        '把 a<R 写成对每个 z@a 都有 z@R。后面只要知道 z@a，就能取出 z 的分割条件。',
        'book2850Cuts', ['a<R'], (d, family) => {
            const real = d(subset, family, 'z');
            const cut = d('.Vcn', d('book2850Real'), 'z');
            d('v.t', real, d('v<.<>1', cut));
        });
    sheet('每个分割都包含在并集里',
        '若 x@z 且 z@a，取 w=z 就能证明 x@Union(a)。以后要把并集外的点排除在 z 外，也会用到这个包含关系。',
        'book2850Member', [], d => inclusion(d, 'z', 'x'));
    sheet('并集包含在每个共同上界里',
        '假定每个 z@a 都包含在 b 里。若 x@Union(a)，总有某个 z@a 含有 x，所以 x@b。后面分别取 b=Q 和 b=u。',
        'book2850Least', ['Vz:(z@a>z<b)'], (d, bound) => {
            const inside = d('vc' + subset, bound, 'x');
            const byMember = d('vv.&m2', d('v' + distribute, inside));
            const byPoint = d('v' + eliminate, d('.Vs', byMember));
            const union = d('v:dUnion,<.<>1', 'x', 'x', 'z', 'a');
            d(asSubset, d('v.t', union, byPoint));
        });
    sheet('空集的子集只能是空集',
        '已知 a 是空集的子集。反过来，空集没有元素，所以它也包含在 a 里。用外延公理得到 a={}。',
        'book2850Empty', ['a<{}'], (d, sub) => {
            const forward = d(subset, sub, 'z');
            const reverse = d('v.>FU', d('.Vcn', d('d{}'), 'z'), 'z@a');
            d('mp', extensionality(d, 'a', '{}'), d('v.<>', forward, reverse));
        });
    sheet('若并集为空，整个族也为空',
        '若 Union(a)={}，每个 z@a 都是空集的子集，因而 z={}。但 z 是实数分割，必须非空。这样 a 就没有成员了。',
        'book2850Void', ['a<R', 'Union(a)={}'], (d, family, empty) => {
            const small = d('<<a8', empty, d('book2850Member'), '1');
            const forced = d('v.t', small, d('.Vcn', d('v>book2850Empty', 'a'), 'z'));
            const cut = d('vc.&2', d('book2850Cuts', family));
            const partition = d('vc:.&1,.&1', cut);
            const nonempty = d('vc:.&1,.&1', partition);
            const impossible = d('vc.m', forced, nonempty, 'z@{}');
            d('book2850Empty', d(asSubset, impossible));
        });
    sheet('把实数上界换成包含上界',
        '取上界 u。只有在 z 和 u 都属于 R 时，才能用 dR<= 把 z<=u 换成 z<u。于是所有 z@a 都包含在 u 里，并集也包含在 u 里。',
        'book2850Bound', ['a<R', upperBound], (d, family, upper) => {
            const real = d(subset, family, 'z');
            const order = d('v.t', real, d('vdR<=', 'z', 'z', 'u'));
            const compare = d('mp', d(collect, d('v.cs', order)), d('.&1', upper));
            const le = d('.Vcn', d('.&2', upper), 'z');
            const contains = d('vc<<.<>1', compare, le);
            leastUpperBound(d, 'u', contains);
        });
    sheet('上界排除了并集等于 Q 的可能',
        '若 Union(a)=Q，就有 Q<u。又因 u 是实数分割，u<Q 且 u≠Q。两边互相包含会推出 u=Q，矛盾。',
        'book2850Proper', ['a<R', upperBound], (d, family, upper) => {
            const small = d('book2850Bound', family, upper);
            const containsQ = d('<:a8,.cs', small, 'Union(a)', 'Q', '1');
            const real = d('<a4', d('book2850Real'), 'u');
            const data = d('<<.<>1', real, d('.&1', upper));
            const insideQ = d(subset, d('.&1', data), 'z');
            const outside = d('c' + subset, containsQ, 'z');
            const same = d('.t', outside, d('>v.<>', insideQ));
            const equal = d('.t', same, extensionality(d, 'u', 'Q'));
            const partition = d(':.&1,.&1', d('.&2', data));
            d(modusTollens, equal, d(':.&1,.&2', partition));
        });
    sheet('写出有理数落在差集里的条件',
        'y 属于 Q 与 b 的差集，恰好说明 y 是有理数且 y 不属于 b。这条等价式对任意 b 都成立。',
        'book2850Diff', [], d => {
            const def = d('vv:d\\,:a7,.=r@', 'b', 'y', 'y', 'Q', 'y', 'b');
            const filter = d('vvd{@|}', 'b', 'y', 'y', 'Q', '~y@b');
            d('vv.<>t', def, filter);
        });
    sheet('并集和它在 Q 中的补集恰好覆盖 Q',
        '并集中的元素都是有理数。反过来，任取有理数 y，若它不在并集里，就属于差集。用外延公理把这两个方向合成等式。',
        'book2850Cover', ['Union(a)<Q'], (d, sub) => {
            const diff = d('<a4', d('book2850Diff'), 'Union(a)');
            const inside = d(subset, sub, 'y');
            const fromDiff = d('v:<.<>1,c.&1', diff);
            const forward = d('v.|m', fromDiff, inside);
            const missing = d('v:<.<>2,.&m1', diff);
            const reverse = d('vc.|s', d('vc:d|,<<.<>2', missing));
            const cases = d('v.<>', forward, reverse);
            const union = d('vdU', 'y', 'y', 'Q\\Union(a)', 'Union(a)');
            const same = d('.Vcn', d('v.<>t', union, cases), 'z');
            const ext = extensionality(d, '(Q\\Union(a))UUnion(a)', 'Q');
            d('mp', ext, same);
        });
    sheet('并集外的有理数也在每个成员之外',
        '从 z<Union(a) 得到 y 不在并集就不在 z 中。保留 y@Q 这个条件，才能把结论写成 y 属于 Q 与 z 的差集。',
        'book2850Outside', ['z<Union(a)'], (d, sub) => {
            const diff = d('book2850Diff');
            const out = d('v<.<>1', d('<a4', diff, 'Union(a)'));
            const misses = d('v<.a30', d(subset, sub, 'y'));
            const notInZ = d('v.t', d('vc.&2', out), misses);
            const both = d('vc.&', d('vc.&1', out), notInZ);
            d('v.t', both, d('v<.<>2', d('<a4', diff, 'z')));
        });
    sheet('在含有 x 的分割 z 中比较大小',
        '若 y 是并集外的有理数，z 的分割条件给出 x<=y 且 x≠y。若 x 是并集的最大元，z 中的每个点也都不超过 x，这与 z 没有最大元矛盾。',
        'book2850Point', ['a<R', 'z@a&x@z'], (d, family, witness) => {
            const member = d('.&1', witness), point = d('.&2', witness);
            const properties = d(':.Ve,mp', d('book2850Cuts', family), member);
            const cut = d('.&2', properties);
            const sub = d(':.Ve,mp', d('book2850Member'), member);
            const order = d(':.&1,.&2', cut);
            const compare = d('mp', d(collect, d('.Ve', order)), point);
            const strict = d('v.t', d('book2850Outside', sub), compare);

            const restrict = d(':v>.t,<a5', d(subset, sub, 'y'), 'x>=y');
            const maximum = d(':>.&:>.Ei,.t', point, 'Vy:(y@z>x>=y)', 'x');
            const transfer = d('.t', restrict, maximum);
            const noMax = d(modusTollens, transfer, d('.&2', cut));
            d('.&', strict, noMax);
        });
    sheet('把逐点结论写回分割的定义',
        '每个 x@Union(a) 都能找到上表所需的 z。比较结论与 z 无关，所以可以消去 z。再把“每个 x 都不是最大元”写成“不存在最大元”。',
        'book2850Order', ['a<R'], (d, family) => {
            const all = d('vv>>book2850Point', 'x', 'z');
            const points = d('mp', d(collect, d('v' + collect, all)), family);
            const byPoint = d('v' + eliminate, points);
            const union = d('v:dUnion,<.<>1', 'x', 'x', 'z', 'a');
            const properties = d('v.t', union, byPoint);
            const order = d('v' + distribute, d('vc.&1', properties));
            const never = d('vc.&2', properties);
            const def = d('v:d&,<.<>1', 'x', 'x@Union(a)', 'Vy:(y@Union(a)>x>=y)');
            const denied = d('v' + modusTollens, def, d('v<.ni', never));
            d('.&', order, d(':.nEVn,<<.<>2', denied));
        });
    sheet('合并条件，判定并集是实数',
        '每个分割都包含在 Q 中，所以并集也包含在 Q 中。族非空保证并集非空，存在实数上界保证并集不等于 Q。再补上覆盖、大小比较和无最大元三个条件。',
        'book2850Assemble', ['a<R&~a={}&Eu:(' + upperBound + ')'], (d, premise) => {
            const pair = d('.&1', premise), family = d('.&1', pair);
            const small = d('vc.&1', d('book2850Cuts', family));
            const rational = leastUpperBound(d, 'Q', small);
            const empty = d('>book2850Void', family);
            const nonempty = d(modusTollens, empty, d('.&2', pair));
            const anyBound = d(collect, d('v>>book2850Proper', 'u'));
            const bounded = d(eliminate, d('mp', anyBound, family));
            const proper = d('mp', bounded, d('.&2', premise));
            const partition = d('.&', d('.&', nonempty, proper), d('book2850Cover', rational));
            const order = d('book2850Order', family);
            const cut = d('.&', d('.&', partition, d('.&1', order)), d('.&2', order));
            const real = d('<a4', d('book2850Real'), 'Union(a)');
            d('<<.<>2', real, d('.&', rational, cut));
        });
    sheet('对集合族 a 作全称概括',
        '上表只用了题设的合取条件。用演绎定理把它移到蕴含号左边，再对 a 作全称概括。',
        null, [], d => d('v>book2850Assemble', 'a'));
    return finish();
}
