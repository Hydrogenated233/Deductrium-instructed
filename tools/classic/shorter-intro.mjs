import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {RuleParser} from '../../guided/engine/fs/metarule.js';
import {context} from '../fixtures/fs-fixtures.mjs';

// Register sheets in notebook order. The dependency graph is made from the
// actual commands (also inside < and :), never from the numerical line order.
const parser = new ASTParser();
const rules = new RuleParser();
const recordings = new Map();
const answers = new Map();
const toolsByRule = {a3:'neg', 'd<>1':'iff', 'd<>2':'iff', 'd|':'andor', 'd&':'andor'};
function sheet(line, title, why, ...commands) {
    const dependencies = new Set(), tools = new Set();
    function visit([op, ...args]) {
        if (args.length) {
            if (op === '<') tools.add('midt');
            else if (op === ':') tools.add('mcmt');
            else throw Error('未开放的元规则 ' + op);
            args.forEach(visit);
        } else if (recordings.has(op)) dependencies.add(recordings.get(op));
        else if (toolsByRule[op]) tools.add(toolsByRule[op]);
        else if (!['mp', 'a1', 'a2'].includes(op)) throw Error('尚未录制 ' + op);
    }
    for (const command of commands) {
        const [op, name] = command.split(' ');
        if (op === 'd') visit(rules.parse(name));
        else if (op === 'hyp') tools.add('hyp');
        else if (op === 'm') tools.add('macro');
        else throw Error(command);
    }
    const entry = {line, title, why, commands, dependencies, tools};
    const name = commands.at(-1).match(/^m (\S+)$/)?.[1];
    if (name) {
        if (recordings.has(name)) throw Error('重复录制 ' + name);
        recordings.set(name, entry);
    }
    answers.set(line, entry);
}

// The first examples of a1, a2, a3 and the proof of A>A remain hand proofs.
// Include their recordings verbatim in standalone proofs that need them.
sheet(82, '录下恒等式', '把两次 a1 的第二个参数分别取成 $0>$0 和 $0。用 a2 消去中间的 $0>$0，留下 $0>$0。',
    'd a1 $0 $0>$0', 'd a1 $0 $0', 'd a2 $0 $0>$0 $0', 'd mp 2 0', 'd mp 3 1', 'm guide82');
sheet(86, '给 a2 第一个条件', '把假设交给 a2，余下的箭头说明还需要 $0>$1 才能推出 $0>$2。',
    'hyp $0>($1>$2)', 'd a2 $0 $1 $2', 'd mp 1 0', 'm guide86');
sheet(80, '在同一前件下使用分离规则', '两条假设都从 $0 出发。guide86 把第一条改写成以第二条为前件的蕴含，恰好可以用一次 mp。',
    'hyp $0>($1>$2)', 'hyp $0>$1', 'd guide86 0', 'd mp 2 1', 'm guide80');
sheet(111, '先给出 $0，再用 $0>$1', '令 H 为 $0>$1。把 H>H 送入 guide86，得到 (H>$0)>(H>$1)。给它添上前件 $0，再用 $0>(H>$0) 补齐条件。',
    'd guide82 $0>$1', 'd guide86 0', 'd a1 (($0>$1)>$0)>(($0>$1)>$1) $0',
    'd mp 2 1', 'd a1 $0 $0>$1', 'd guide80 3 4', 'm guide111');
sheet(84, '用 a3 去掉两端的否定', '把 ~$0>~$1 交给 a3。去掉两个否定后，箭头从 $1 指向 $0。',
    'hyp ~$0>~$1', 'd a3 $0 $1', 'd mp 1 0', 'm guide84');

// This exercise belongs to the interleaved chapter and precedes line 116.
// Supply the same recording for independent replay without editing line 253.
sheet(253, '把两条蕴含接起来', '先让 $1>$2 带上前件 $0。用 a2 把 $0>$1 接进去，就能从 $0 推到 $2。',
    'hyp $0>$1', 'hyp $1>$2', 'd a1 $1>$2 $0', 'd mp 2 1',
    'd a2 $0 $1 $2', 'd mp 4 3', 'd mp 5 0', 'm guide253');

sheet(116, '合并两个相同的前件', '已知 $0>($0>$1)，guide80 还要一条 $0>$0。这个条件正是 guide82。',
    'hyp $0>($0>$1)', 'd guide82 $0', 'd guide80 0 1', 'm introRepeat');
sheet(116, '把双重否定消去录成通式', '把以前对 a 的证明改用 $0。由 ~~$0 出发，先得到 ~~~~$0>~~$0。两次 a3 先后给出 ~$0>~~~$0 和 ~~$0>$0，最后合并重复的 ~~$0。',
    'd a1 ~~$0 ~~~~$0', 'd a3 ~~~$0 ~$0', 'd guide253 0 1', 'd a3 $0 ~~$0',
    'd guide253 2 3', 'd introRepeat 4', 'm introDNE');
sheet(116, '引入双重否定', '把消去律用在 ~$0 上，得到 ~~~$0>~$0。按 a3 的顺序读回去，正好是 $0>~~$0。',
    'd introDNE ~$0', 'd a3 ~~$0 $0', 'd mp 1 0', 'm introDNI');
sheet(116, '更换蕴含的前件', '给定 $0>$1，要把 $1>$2 的起点移到 $0。先用 a1 和 a2 得到 ($1>$2)>(($0>$1)>($0>$2))，再把题设放到同一前件下。',
    'hyp $0>$1', 'd a1 $1>$2 $0', 'd a2 $0 $1 $2', 'd guide253 1 2',
    'd a1 $0>$1 $1>$2', 'd mp 4 0', 'd guide80 3 5', 'm introPre');
sheet(116, '更换蕴含的后件', '已知 $0>$1，先在它前面加上 $2。用 a2 展开后，只要给出 $2>$0 就能得到 $2>$1。',
    'hyp $0>$1', 'd a1 $0>$1 $2', 'd mp 1 0', 'd a2 $2 $0 $1', 'd mp 3 2', 'm introPost');
sheet(116, '从正向蕴含得到逆否命题', '要让 a3 给出 ~$1>~$0，需要 ~~$0>~~$1。先沿 ~~$0>$0 更换起点，再沿 $1>~~$1 更换终点。保留最外层的 $0>$1，后面可以整条引用。',
    'd introDNE $0', 'd introPre 0 $1', 'd introDNI $1', 'd introPost 2 ~~$0',
    'd guide253 1 3', 'd a3 ~$0 ~$1', 'd guide253 4 5', 'm introContra');
sheet(116, '否定蕴含的后件', '若 $1 成立，a1 就给出 $0>$1。对这句话取逆否，代入题设 ~($0>$1) 即得 ~$1。',
    'hyp ~($0>$1)', 'd a1 $1 $0', 'd introContra $1 $0>$1', 'd mp 2 1', 'd mp 3 0', 'm guide116');

sheet(120, '前件为假时推出蕴含', '在 ~$0 下，a1 给出 ~$1>~$0。沿 a3 把后者换成 $0>$1，外层的 ~$0 保留下来。',
    'd a1 ~$0 ~$1', 'd a3 $1 $0', 'd guide253 0 1', 'm introFalse');
sheet(120, '否定蕴含迫使前件成立', '从 ~$0 出发能推出 $0>$1，也就能推出 ~~($0>$1)。把第二端看成对 ~($0>$1) 的否定，就可以用 guide84。',
    'd introFalse $0 $1', 'd introDNI $0>$1', 'd guide253 0 1', 'd guide84 2', 'm book120L12');
sheet(120, '把否定蕴含交给通式', '让 ~($0>$1) 充当刚证出的蕴含的前件。录下的 guide120 只需这一条假设。',
    'hyp ~($0>$1)', 'd book120L12 $0 $1', 'd mp 1 0', 'm guide120');

sheet(117, '把反例的两个条件写入结论', '有了 $0，guide111 给出 ($0>$1)>$1。对内层蕴含取逆否，就能从 ~$1 否定整个 $0>$1。两条条件都留在式中，稍后可代入复合命题。',
    'd guide111 $0 $1', 'd introContra $0>$1 $1', 'd guide253 0 1', 'm introCounter');
sheet(117, '代入使蕴含失败的两个条件', '先给出前件 $0，再给出后件的否定 ~$1。第二次 mp 才得到 ~($0>$1)。',
    'hyp $0', 'hyp ~$1', 'd introCounter $0 $1', 'd mp 2 0', 'd mp 3 1', 'm guide117');

sheet(122, '从定义的反方向得到排中律', '把析取右项取成 ~p，定义右边就是 ~p>~p。对互推用 d<>1 后，guide116 否定内层后件，得到反向箭头的双重否定。消去两层否定，再代入恒等式。',
    'd d| p ~p', 'd d<>1 p|~p ~p>~p', 'd mp 1 0', 'd guide116 2',
    'd introDNE (~p>~p)>(p|~p)', 'd mp 4 3', 'd guide82 ~p', 'd mp 5 6');
sheet(252, '给三重否定添上前件', '把双重否定导入的参数取成 ~a，得到 ~a>~~~a。<a1 接收这一行，只需再指定新增的前件 ~~a。',
    'd introDNI ~a', 'd <a1 0 ~~a');

sheet(125, '交换不能同时成立的两个条件', '将 $0>~$1 的起点换成 ~~$0，得到 ~~$0>~$1。把 ~~$0 看成对 ~$0 的否定，a3 就给出 $1>~$0。',
    'd introDNE $0', 'd introPre 0 ~$1', 'd a3 ~$0 $1', 'd guide253 1 2', 'm introFlip');
sheet(125, '排除 p 和 ~p 同时成立', '由合取定义可从 p&~p 推出 ~(p>~~p)。用 introFlip 交换这两个条件，再代入已经证过的 p>~~p。',
    'd d& p ~p', 'd <d<>1 0', 'd guide120 1', 'd <introFlip 2',
    'd introDNI p', 'd mp 3 4');

sheet(129, '若 ~A 能推出 A，就能断定 A', '在反例通式里把前件取成 ~$0，后件取成 $0。两个条件恰好都是 ~$0。把它们合并，得到 ~$0>~(~$0>$0)，再用 a3 消去两端的否定。',
    'd introCounter ~$0 $0', 'd introRepeat 0', 'd <a3 1', 'm book129L20');
sheet(129, '把 Peirce 律化为刚证的情形', '若 ~p 成立，就有 p>q。沿这条蕴含把 (p>q)>p 的起点换成 ~p，得到了 ~p>p。接上上一表，就可推出 p。',
    'd introFalse p q', 'd introPre 0 p', 'd book129L20 p', 'd <introPost 2 1');

sheet(137, '用两个方向构造互推', '把正向箭头当作前件，反向箭头的否定当作后件。guide117 要求后件为假，所以要先给反向箭头加两层否定，才能用 d<>2 收回互推。',
    'hyp $0>$1', 'hyp $1>$0', 'd <introDNI 1', 'd guide117 0 2', 'd <d<>2 3', 'm guide137');
sheet(139, '用同一条恒等式证两个方向', '把 a>a 同时放进 guide137 的两个条件，正反两向就都齐了。',
    'd guide82 a', 'd guide137 0 0');
sheet(141, '从互推取出正向蕴含', 'd<>1 把互推展开成一个否定的蕴含。它的前件就是 $0>$1，交给 guide120 即可。',
    'hyp $0<>$1', 'd <d<>1 0', 'd guide120 1', 'm guide141');
sheet(143, '从互推取出反向蕴含', '展开后，内层的后件是 ~($1>$0)。guide116 再否定一次这个后件，所以还要消去双重否定。',
    'hyp $0<>$1', 'd <d<>1 0', 'd guide116 1', 'd <introDNE 2', 'm guide143');
sheet(145, '交换互推的左右两端', '先取出 $1>$0，再取出 $0>$1。按这个次序交给 guide137，所得互推就以 $1 为左端。',
    'hyp $0<>$1', 'd guide143 0', 'd guide141 0', 'd guide137 1 2', 'm guide145');

sheet(147, '把互推的交换写成一条蕴含', '记 A 为 $0>$1，B 为 $1>$0。展开后要从 ~(A>~B) 走到 ~(B>~A)。先用 introFlip 从 B>~A 推出 A>~B，取逆否时箭头恰好转回所需方向。',
    'd d<>1 $0 $1', 'd introFlip $1>$0 $0>$1', 'd <introContra 1',
    'd guide253 0 2', 'd d<>2 $1 $0', 'd guide253 3 4', 'm book147L18');
sheet(147, '把交换的两个方向合成互推', '在刚录好的蕴含里交换 $0、$1，再把两次所得的箭头交给 guide137。',
    'd book147L18 $0 $1', 'd book147L18 $1 $0', 'd guide137 0 1');
sheet(149, '沿中间命题往返各走一次', '正向依次取两条假设的正向箭头，经 $1 到 $2。回程先取第二条假设的反向箭头，经 $1 回到 $0，最后将两条链合成互推。',
    'hyp $0<>$1', 'hyp $1<>$2', 'd guide141 0', 'd guide141 1', 'd guide253 2 3',
    'd guide143 1', 'd guide143 0', 'd guide253 5 6', 'd guide137 4 7', 'm guide149');
sheet(151, '用导入和消去证明双重否定等价', '左端是 $0，先写 $0>~~$0，再写返回的 ~~$0>$0。交换这两行就会得到方向相反的互推。',
    'd introDNI $0', 'd introDNE $0', 'd guide137 0 1');
sheet(153, '更换前件时反向使用互推', '要从 ~~$0>$2 得到 $1>$2，先要从 $1 走到 ~~$0。反方向则从 ~~$0 走到 $1。两次 introPre 都保留同一个终点 $2。',
    'hyp $0<>$1', 'd guide143 0', 'd introDNI $0', 'd <introPost 2 1', 'd introPre 3 $2',
    'd introDNE $0', 'd guide141 0', 'd <introPost 6 5', 'd introPre 7 $2',
    'd guide137 4 8', 'm guide153');

sheet(157, '展开析取', 'd| 给出的是互推。用 guide141 取出从 $0|$1 到 ~$0>$1 的方向。',
    'd d| $0 $1', 'd guide141 0');
sheet(159, '把蕴含折回析取', '同一个 d|，这次用 guide143 取反向箭头。把两步写成 :d|,guide143，冒号左起的第一条规则把结果交给第二条。',
    'd :d|,guide143 $0 $1');
sheet(161, '已知左项时引入析取', '由 $0 得到 ~~$0，添上前件 ~$1，再用 guide84 得到 ~$0>$1。<:d|,guide143 以这条蕴含为条件，直接给出析取。',
    'hyp $0', 'd <introDNI 0', 'd <a1 1 ~$1', 'd guide84 2', 'd <:d|,guide143 3', 'm guide161');
sheet(163, '已知右项时引入析取', '已知 $1，要得到 ~$0>$1，只需用 <a1 添上前件 ~$0。沿定义的反方向收回 $0|$1。',
    'hyp $1', 'd <a1 0 ~$0', 'd <:d|,guide143 1', 'm guide163');
sheet(165, '合并两个相同的析取项', '展开 $0|$0，得到 ~$0>$0。这正是证明 Peirce 律时录过的 book129L20 的前件。',
    'hyp $0|$0', 'd <:d|,guide141 0', 'd <book129L20 1', 'm guide165');
sheet(167, '交换析取的两个分支', '展开得 ~$0>$1。给后件加上两层否定，得到 ~$0>~~$1。guide84 将它改成 ~$1>$0，恰好能收回 $1|$0。',
    'hyp $0|$1', 'd <:d|,guide141 0', 'd introDNI $1', 'd <introPost 2 1', 'd <a3 3',
    'd <:d|,guide143 4', 'm guide167');

sheet(169, '把三个分支重新分组', '记 D 为 $0|$1。原假设给出 ~D>$2。若 ~$0 和 ~$1 都成立，反例通式能排除 ~$0>$1，因而排除 D。把 ~D>$2 接在这两层条件之后，先收回 $1|$2，再收回外层析取。',
    'hyp ($0|$1)|$2', 'd <:d|,guide141 0', 'd :d|,guide141 $0 $1', 'd <introContra 2',
    'd <introPost 1 3', 'd introPost 4 ~$1', 'd introCounter ~$0 $1', 'd <introPost 5 6',
    'd :d|,guide143 $1 $2', 'd <introPost 8 7', 'd <:d|,guide143 9', 'm guide169');
sheet(171, '两个分支都失败时否定析取', '把 ~$0 当作前件，$1 当作后件。两条假设正好使 ~$0>$1 失败。对析取定义的正向箭头取逆否，就能排除 $0|$1。',
    'hyp ~$0', 'hyp ~$1', 'd guide117 0 1', 'd :d|,guide141 $0 $1', 'd <introContra 3',
    'd mp 4 2', 'm guide171');

sheet(177, '从合取得到否定蕴含', 'd& 给出的互推右端是 ~($0>~$1)。把定义交给 guide141，取出从合取出发的方向。',
    'd :d&,guide141 $0 $1');
sheet(179, '把否定蕴含收回合取', '将 d& 交给 guide143。所得蕴含的前件要否定整个 $0>~$1，后件才是合取。',
    'd :d&,guide143 $0 $1');
sheet(181, '用两项构造合取', '按定义要排除 $0>~$1。要让它的后件失败，guide117 需要 ~~$1，给第二条假设加两层否定即可。',
    'hyp $0', 'hyp $1', 'd <introDNI 1', 'd guide117 0 2', 'd <:d&,guide143 3', 'm guide181');
sheet(183, '提取合取的左项', '展开 $0&$1 后，guide120 从 ~($0>~$1) 取出前件 $0。',
    'hyp $0&$1', 'd <:d&,guide141 0', 'd guide120 1', 'm guide183');
sheet(185, '提取合取的右项', '展开合取后，guide116 否定后件 ~$1，得到 ~~$1。消去双重否定才是所求的 $1。',
    'hyp $0&$1', 'd <:d&,guide141 0', 'd guide116 1', 'd <introDNE 2', 'm guide185');
sheet(187, '交换合取的两个分量', '从同一行先取右项 $1，再取左项 $0。按这个顺序交给 guide181，就得到 $1&$0。',
    'hyp $0&$1', 'd guide185 0', 'd guide183 0', 'd guide181 1 2', 'm guide187');
sheet(189, '把右边两项先合在一起', '先分出 $0&$1 和 $2，再从左边取出 $1。把 $1 与 $2 合好以后，最外层还缺的 $0 也从 $0&$1 里取。',
    'hyp ($0&$1)&$2', 'd guide183 0', 'd guide185 0', 'd guide185 1', 'd guide181 3 2',
    'd guide183 1', 'd guide181 5 4', 'm guide189');
sheet(191, '左项失败时排除合取', '已知 ~$0，需要一条以 $0 为后件的蕴含来取逆否。把合取的展开式接到 book120L12 上，得到 ($0&$1)>$0。',
    'hyp ~$0', 'd :d&,guide141 $0 $1', 'd book120L12 $0 ~$1', 'd <introPost 2 1',
    'd <introContra 3', 'd mp 4 0', 'm guide191');
sheet(193, '右项失败时排除合取', '由 ~$1 可知 $0>~$1。合取却会推出它的否定。用 introFlip 把这两项交换，就能从 $0>~$1 排除整个合取。',
    'hyp ~$1', 'd <a1 0 $0', 'd :d&,guide141 $0 $1', 'd <introFlip 2', 'd mp 3 1', 'm guide193');

sheet(173, '从一个分量失败推出合取失败', '把左边展开为 ~~$0>~$1，再把起点换成 $0。所得 $0>~$1 恰与合取定义右边相反，用合取展开式的逆否命题收尾。',
    'd :d|,guide141 ~$0 ~$1', 'd introDNI $0', 'd introPre 1 ~$1', 'd <introPost 2 0',
    'd :d&,guide141 $0 $1', 'd <introContra 4', 'd introDNI $0>~$1',
    'd <introPost 5 6', 'd <introPost 7 3', 'm book173L22');
sheet(173, '从合取失败推出至少一个分量失败', '对收回合取的箭头取逆否，得到 ~($0&$1)>~~($0>~$1)。消去外层的双重否定，再把内层起点换成 ~~$0，就能收回 ~$0|~$1。',
    'd :d&,guide143 $0 $1', 'd <introContra 0', 'd introDNE $0>~$1', 'd <introPost 2 1',
    'd introDNE $0', 'd introPre 4 ~$1', 'd <introPost 5 3', 'd :d|,guide143 ~$0 ~$1',
    'd <introPost 7 6', 'm book173L30');
sheet(173, '合成德摩根律', '先给出从 ~$0|~$1 到 ~($0&$1) 的方向，再给出返回的方向。guide137 将两者合成题目要求的互推。',
    'd book173L22 $0 $1', 'd book173L30 $0 $1', 'd guide137 0 1');

// Build only the prerequisite closure for this answer. Keeping the original
// registration order also gives continuousClassic byte-for-byte equal copies.
const original = new Set([82, 86, 84, 253]);
export function shortenIntro(line, parts) {
    const final = answers.get(line);
    if (!final || original.has(line)) return parts;
    const needed = new Set();
    function include(entry) {
        if (needed.has(entry)) return;
        entry.dependencies.forEach(include);
        needed.add(entry);
    }
    include(final);
    const sheets = [...recordings.values()].filter(entry => entry !== final && needed.has(entry));
    sheets.push(final);
    const tools = new Set(parts.flatMap(p => p.tools?.flat() ?? []));
    const requires = new Set(parts.flatMap(p => p.requires ?? []));
    for (const entry of sheets) {
        entry.tools.forEach(id => tools.add(id));
        if (entry.line === line) for (const dependency of entry.dependencies) {
            if (dependency.line !== line) requires.add(dependency.line);
        }
    }
    const gui = context({sourceLine:line}, [...tools], undefined, true);
    const fs = gui.formalSystem;
    const pages = sheets.map(({title, why, commands}) => {
        fs.propositions = [];
        const page = {title, why, commands:[...commands], results:[]};
        for (const command of commands) {
            const [op, name, ...args] = command.split(' ');
            try {
                if (op === 'm') {
                    if (!gui.unlockedMacro || fs.deductions[name]) throw Error('无法录制 ' + name);
                    fs.addMacro(name, '录制*');
                    gui.addToDeductions(name);
                    page.statement = parser.stringifyTight(fs.deductions[name].value);
                    page.results.push('录得 ' + page.statement);
                    continue;
                }
                if (op === 'hyp') {
                    if (!gui.unlockedHyp) throw Error('尚未开放假设');
                    fs.addHypothese(parser.parse(name));
                } else {
                    const rule = gui.getDeduction(name);
                    if (!rule) throw Error('不可用的规则 ' + name);
                    const n = rule.conditions.length;
                    if (args.length !== n + rule.replaceNames.length) throw Error('参数数目不符 ' + parser.stringifyTight(rule.value));
                    fs.deduct({deductionIdx:name, conditionIdxs:args.slice(0, n).map(Number),
                        replaceValues:args.slice(n).map(v => parser.parse(v))});
                }
                page.results.push(parser.stringifyTight(fs.propositions.at(-1).value));
            } catch (error) {
                throw Error([line, title, command, error].join(' / '));
            }
        }
        return page;
    });
    if (pages.at(-1).results.at(-1) !== parts.at(-1).results.at(-1)) {
        throw Error('验题结果不符 ' + line + ' ' + pages.at(-1).results.at(-1));
    }
    pages[0].tools = [...tools].sort().map(id => [id]);
    pages[0].requires = [...requires];
    return pages;
}
