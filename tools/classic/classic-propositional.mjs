import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {context, replay} from '../fixtures/fs-fixtures.mjs';

const parser = new ASTParser();
const ast = new ASTMgr();
const tight = value => parser.stringifyTight(value);

// Construct with the old kernel's proof bodies, then expand every rule that
// the learner cannot call. The expanded proof is replayed in a fresh context.
const recipes = {
    111: d => d('.cs', [d('.i', [], '$0>$1')]),
    116: d => d('mp', [d('.m&2', [], '$0', '$1'), 0]),
    120: d => d('mp', [d('.m&1', [], '$0', '$1'), 0]),
    122: d => d('mp', [d('<.<>2', [d('d|', [], 'p', '~p')]), d('.i', [], '~p')]),
    125: d => d('mp', [
        d('<.a30', [d('<.<>1', [d('d&', [], 'p', '~p')])]),
        d('mp', [d('.ni', [], 'p>~~p'), d('.ni', [], 'p')])
    ]),
    129: d => d('.pierce', [], 'p', 'q'),
    141: d => d('mp', [d('.<>1', [], '$0', '$1'), 0]),
    143: d => d('mp', [d('.<>2', [], '$0', '$1'), 0]),
    147: d => d('.<>', [d('>.<>s', [], '$0', '$1'), d('>.<>s', [], '$1', '$0')]),
    149: d => d('.<>t', [0, 1]),
    153: d => d('.<>r>', [
        d('.<>t', [d('.<>s', [d('.n', [], '$0')]), 0]),
        d('.<>i', [], '$2')
    ]),
    157: d => d('<.<>1', [d('d|', [], '$0', '$1')]),
    159: d => d('<.<>2', [d('d|', [], '$0', '$1')]),
    169: d => d('.|a', [0]),
    171: d => d('.|n', [0, 1]),
    173: d => d('.<>', [d('>.nn|&', [], '$0', '$1'), d('>.n&|', [], '$0', '$1')]),
    177: d => d('<.<>1', [d('d&', [], '$0', '$1')]),
    179: d => d('<.<>2', [d('d&', [], '$0', '$1')]),
    187: d => d('.&s', [0]),
    189: d => d('.&a', [0]),
    191: d => d('.&n1', [0], '$1'),
    193: d => d('.&n2', [0], '$0'),
    219: d => d('.cs', [d('>>ccmp', [], '$0', '$1', '$2', '$3')]),
    221: d => d('>.cs', [], '$0', '$1', '$2'),
    255: d => d('mp', [d('a1', [], '~~a>a', '~~a'), d('.ne', [], 'a')]),
    257: d => d('mp', [d('a2', [], '~~a', '~~a', 'a'), d('mp', [d('a1', [], '~~a>a', '~~a'), d('.ne', [], 'a')])]),
    269: d => d('.m', [1, 0], '~$1'),
    287: d => d('>>.m2', [], 'b', 'c'),
    288: d => d('.cs', [d('>>.m2', [], 'b', 'c')]),
    289: d => d('>>.m1', [], 'b', 'c'),
    290: d => d('.cs', [d('>>.m1', [], 'b', 'c')]),
    301: d => {
        const eq = d('d&', [], 'a', 'b');
        const underImp = d('.<>r>', [eq, d('.<>i', [], 'c')]);
        const curried = d('.<>', [
            d('>.&m1', [], 'a', 'b', 'c'),
            d('>.&m2', [], 'a', 'b', 'c')
        ]);
        d('.<>t', [d('.<>s', [underImp]), curried]);
    },
    684: d => d('.<>r<>', [0, 1]),
    686: (d, proof, target) => d(proof.metaCompleteTheorem(target, 'truth686', '攻略*'), [], '$0', '$1'),
    687: d => d('.<>r&', [0, 1]),
    689: d => d('.<>r|', [0, 1]),
    698: d => {
        const absorb = (premise, letter) => d('.<>', [
            d('>.&2', [], 'a', letter),
            d('c.&', [premise, d('.i', [], letter)])
        ]);
        d('.<>r<>', [absorb(0, 'b'), absorb(1, 'c')]);
    },
    700: d => {
        const a = d('.i', [], 'a');
        const unionEq = d('c.<>TT', [d('c.|1', [a], 'b'), d('c.|1', [a], 'c')]);
        const operandsEq = d('c.<>FF', [d('<.a32', [0]), d('<.a32', [1])]);
        const whenTrue = d('c.<>TT', [unionEq, operandsEq]);
        const notA = d('.i', [], '~a');
        const absorb = letter => {
            const implies = d('c.|m', [d('c.>FU', [notA], letter), d('<a1', [d('.i', [], letter)], '~a')]);
            const implied = d('<a1', [d('>.|2', [], letter, 'a')], '~a');
            return d('c.<>', [implies, implied]);
        };
        const whenFalse = d('c.<>r<>', [absorb('b'), absorb('c')]);
        d('.m2', [whenTrue, whenFalse]);
    }
};

export function propositionalRecipes(q, packs = []) {
    const recipe = recipes[q.sourceLine];
    if (!recipe) return null;
    const available = context(q, packs);
    const proof = context(q).formalSystem;
    proof.fastmetarules = 'cvuqe><:#zZQR';
    const goal = parser.parse(q.target);
    const hypotheses = q.kind === 'd' ? goal.nodes[0].nodes : [];
    const target = q.kind === 'd' ? goal.nodes[1].nodes[0] : goal;
    for (const h of hypotheses) proof.addHypothese(h);
    recipe((deductionIdx, conditionIdxs, ...values) => proof.deduct({
        deductionIdx, conditionIdxs, replaceValues: values.map(v => parser.parse(v))
    }), proof, target);
    if (!ast.equal(proof.propositions.at(-1).value, target)) throw Error('命题推导未达到目标 '+q.sourceLine);

    // Expand only the dependency chain of the conclusion, and share identical
    // intermediate propositions. Hypothesis rows retain their original order.
    const unexpanded = proof.propositions;
    proof.propositions = unexpanded.slice(0, hypotheses.length);
    const expandPackLemma = [684, 687, 689].includes(q.sourceLine);
    const indices = new Map();
    const formulas = new Map(proof.propositions.map(({value}, i) => [tight(value), i]));
    const steps = [];
    const expanded = new Map(hypotheses.map((_, i) => [i, i]));
    function expand(i) {
        if (expanded.has(i)) return expanded.get(i);
        const {from, value} = unexpanded[i];
        const formula = tight(value);
        if (i !== unexpanded.length - 1 && formulas.has(formula)) return formulas.get(formula);
        const step = {...from, conditionIdxs: from.conditionIdxs.map(expand)};
        const start = proof.propositions.length;
        const end = proof.deduct(step, substep => {
            if (substep !== step || !expandPackLemma) {
                if (available.getDeduction(substep.deductionIdx)) return null;
            }
            if (!proof.generateDeduction(substep.deductionIdx)?.steps?.length) throw Error('未解锁 '+substep.deductionIdx);
            return 'deep';
        });
        for (let j = start; j <= end; j++) {
            const entry = proof.propositions[j];
            const key = tight(entry.value);
            const prior = formulas.get(key);
            if (prior !== undefined && !(j === end && i === unexpanded.length - 1)) {
                indices.set(j, prior);
                continue;
            }
            const id = hypotheses.length + steps.length;
            indices.set(j, id);
            formulas.set(key, id);
            const {deductionIdx, conditionIdxs, replaceValues} = entry.from;
            steps.push([deductionIdx, conditionIdxs.map(k => k < hypotheses.length ? k : indices.get(k)), replaceValues.map(tight)]);
        }
        expanded.set(i, end);
        return end;
    }
    expand(unexpanded.length - 1);
    const used = new Set();
    function visit(i) {
        if (i < hypotheses.length || used.has(i)) return;
        used.add(i);
        for (const ref of steps[i - hypotheses.length][1]) visit(ref);
    }
    visit(hypotheses.length + steps.length - 1);
    const compactIndices = new Map(hypotheses.map((_, i) => [i, i]));
    const compact = [];
    for (const [i, [rule, refs, args]] of steps.entries()) {
        const index = i + hypotheses.length;
        if (!used.has(index)) continue;
        compactIndices.set(index, hypotheses.length + compact.length);
        compact.push([rule, refs.map(ref => compactIndices.get(ref)), args]);
    }
    replay(q, compact, packs);
    const sketch=unexpanded.slice(hypotheses.length).map(({from})=>[
        from.deductionIdx,from.conditionIdxs,from.replaceValues.map(tight)
    ]);
    return {steps:compact,sketch};
}



const explanations = {
    111: '把恒等式的整个前件取成 $0>$1。右侧是 $0>$1，交换外层的 $0>$1 与内层的 $0，就得到目标。',
    116: '先用 a1 得到 $1>($0>$1)。把这条蕴含作逆否，再用已给的 ~($0>$1)，便能否定 $1。',
    120: '在 ~$0 下，逆否公理足以推出 $0>$1。对这条蕴含作逆否，从 ~($0>$1) 得到 ~~$0，再消去双重否定。',
    122: '把 d| 中的两项取成 p 和 ~p。定义右边是 ~p>~p，先证这个恒等式，再沿定义的反方向得到 p|~p。',
    125: '设合取的右项为 ~p。按 d&，p&~p 会推出 ~(p>~~p)。双重否定导入给出 p>~~p，于是合取不能成立。',
    129: '设 H 为 (p>q)>p。若 p>q 成立，H 直接给出 p。若 ~(p>q) 成立，否定蕴含的前件引理也给出 p。在共同条件 H 下合并这两种情况。',
    141: 'd<>1 给出 ~(($0>$1)>~($1>$0))。否定一个蕴含时，它的前件必须成立，于是得到 $0>$1。',
    143: '展开互推后，~($1>$0) 位于被否定的蕴含的后件。否定该后件，再从 ~~($1>$0) 消去双重否定。',
    147: '把 $0<>$1 拆成两条蕴含，按相反次序合回去得到 $1<>$0。交换 $0 和 $1 可证反方向。',
    149: '先把两个互推假设各拆成正反两条蕴含。正向从 $0 经 $1 到 $2，反向从 $2 经 $1 回到 $0，再合成 $0<>$2。',
    153: '双重否定消去与导入先给出 ~~$0<>$0，再用已有的 $0<>$1 连到 $1。外层蕴含的后件固定为 $2，替换时只需比较前件。',
    157: 'd| 把 $0|$1 写成与 ~$0>$1 等价的式子。取互推定义中从析取到蕴含的方向。',
    159: '先取 d| 的两个参数 $0 和 $1，再从定义结果取右到左的方向，把 ~$0>$1 折回析取。',
    169: '先展开最外层的析取，得到 ~($0|$1)>$2。等到 ~$0 和 ~$1 都放入共同前件后，可以构造 ~($0|$1) 并推出 $2。最后用 d| 收回右侧的两个析取。',
    171: '按 d|，若 $0|$1 成立，便有 ~$0>$1。第一个假设给了 ~$0，代入会得到与第二个假设冲突的 $1。',
    173: '分别证明两个方向。若 ~$0 或 ~$1 成立，$0&$1 就不能成立。反方向把 ~$0|~$1 展开为 ~~$0>~$1，消去 ~~$0 后，只需看 $0 和 $1 同时成立会产生什么矛盾。',
    177: '把 d& 用于 $0 和 $1，得到合取与否定蕴含之间的互推，再取从合取到 ~($0>~$1) 的方向。',
    179: 'd& 的右项是 ~($0>~$1)。取互推的反方向即可把这个式子收回 $0&$1。',
    187: '从 $0&$1 分别取出 $0 和 $1。再把 $1 作为新合取的第一项，把 $0 放到第二项。',
    189: '先从最外层取出 $0&$1 和 $2，再拆开 $0&$1。重组时先合出 $1&$2，然后在左边接上 $0。',
    191: '合取 $0&$1 可以推出 $0。对这条蕴含取逆否，就能用现有的 ~$0 否定整个合取。',
    193: '合取 $0&$1 可以推出 $1。先作逆否，再把 ~$1 代入。',
    219: '在共同条件 $0、$1 下，用 $2>$3 和 $2 得到 $3。把两个待用的蕴含收进结论后，再交换它们作为外层前件的次序。',
    221: '在 $0>($1>$2) 下，给定 $1 和 $0，先用 $0 得到 $1>$2，再用 $1 得到 $2。把前件按 $1、$0 的顺序收回。',
    255: '用双重否定消去证明 ~~a>a，再用 a1 给这条定理加上前件 ~~a。',
    257: '先给 ~~a>a 加一个重复的前件 ~~a。把所得的 ~~a>(~~a>a) 与 a2 的三个参数 ~~a、~~a、a 对齐。',
    269: '从 $0 可得 ~~$0，再用 a3 把 ~~$1 到 ~~$0 的蕴含翻成 ~$0>~$1，最后应用 ~$0。',
    287: 'b 和 ~b 两种情况都有指向 c 的蕴含。用 .m2 合并两种情况，再用演绎元规则把这两条蕴含收入结论。',
    288: '仍用 .m2 合并 b 与 ~b 的两种情况，再交换外层的 b>c 和 ~b>c，使 ~b>c 位于最外层。',
    289: '在 ~b 下，两个蕴含分别给出 ~c 和 c。.m1 用这个矛盾推出 b，演绎元规则再把两个条件收入结论。',
    290: '先用 .m1 将 ~b 下的 c 与 ~c 合成 b，再把 ~b>c 放到最外层。',
    301: 'd& 允许把蕴含的前件 ~(a>~b) 换成 a&b。在 (a&b)>c 与 a>(b>c) 之间，两个方向分别对应拆开合取假设、把它们重新合在一起。',
    684: '第一个方向把 $a2 经 $a1 连到 $b1，再连到 $b2。反方向则把 $a1 经 $a2 连到 $b2，再连到 $b1。两条等价链都放在各自的共同前件下。',
    686: '分 $0 与 $1 的四种真假取值。两项相同时，$0<>$1 为真而 ~$0<>$1 为假。两项不同时，两式的真假互换，因此否定前式与后式在四种取值下都一致。',
    687: '先用 d& 把两个合取展开成否定蕴含。在蕴含里替换 $a1 和 ~$b1，再将否定蕴含收回 $a2&$b2。',
    689: '按 d|，析取的左项先取否定再进入蕴含前件。把 ~$a1 替换成 ~$a2，同时在后件把 $b1 替换成 $b2，最后用 d| 收回析取。',
    698: 'a&b 蕴含 b，而 b>a 允许从 b 还原 a&b，所以 a&b<>b。对 c 同样得到 a&c<>c，然后在最内层的互推两边各换一次。',
    700: '在 a 下，两个析取都真，而两条题设的逆否推出 b、c 都假。在 ~a 下，a|b 与 b 等价，a|c 与 c 等价。两种情况下都得到目标，再用 .m2 合并。'
};

export function propositionalExplanation(q) {
    return explanations[q.sourceLine];
}
