import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {context} from '../fixtures/fs-fixtures.mjs';

const parser = new ASTParser();
const tight = ast => parser.stringifyTight(ast);

export function shortenSuccessor(line, parts, source) {
    if (line !== 616) return parts;
    const tools = ['.1st','.prop','1st','a7','a8','aReg','andor','dU','d{..}','d{.}',
        'hyp','iff','macro','mcmt','mct','mcvt','mdt','midt','neg'];
    const gui = context({sourceLine:line}, tools, undefined, true);
    const fs = gui.formalSystem, pages = [];
    function sheet(title, why, commands, groups) {
        const page = {title, why, commands:[...commands], results:[]};
        if (groups) page.groups = groups;
        fs.propositions = [];
        for (const command of commands) {
            const [op, name, ...args] = command.split(' ');
            try {
                if (op === 'm') {
                    if (!gui.unlockedMacro || fs.deductions[name]) throw Error('不能录制 ' + name);
                    fs.addMacro(name, '录制*');
                    gui.addToDeductions(name);
                    page.statement = tight(fs.deductions[name].value);
                    page.results.push('录得 ' + page.statement);
                    continue;
                }
                if (op === 'hyp') {
                    if (!gui.unlockedHyp) throw Error('未开放假设');
                    fs.addHypothese(parser.parse(name));
                } else {
                    const rule = gui.getDeduction(name);
                    if (op !== 'd' || !rule) throw Error('未解锁 ' + name);
                    const n = rule.conditions.length;
                    if (args.length !== n + rule.replaceNames.length) throw Error(tight(rule.value));
                    fs.deduct({deductionIdx:name, conditionIdxs:args.slice(0,n).map(Number),
                        replaceValues:args.slice(n).map(v => parser.parse(v))});
                }
                page.results.push(tight(fs.propositions.at(-1).value));
            } catch (err) {
                throw Error([title, command, err, ...page.results].join('\n'));
            }
        }
        pages.push(page);
    }
    sheet('取出无序对的第一个元素', '在无序对定义里取 $0 作待检验的元素。左支 $0=$0 就能保证它属于无序对。', source[530][2].commands);
    sheet('取出无序对的第二个元素', '这次取 $1 作待检验的元素，利用右支 $1=$1。', source[530][3].commands);

    // Keep the bound y of aReg distinct from the two objects x and w.
    sheet('用正则公理排除相互属于', '设 P={x,w}。若 x 属于 w 且 w 属于 x，那么 P 的每个成员都与 P 有公共元素。这与正则公理矛盾，所以在这两个假设下可以推出 x=w。', [
        'hyp x@w', 'hyp w@x', 'd book530L3 x w', 'd book530L4 w x',
        'd aReg', 'd <a4 4 {x,w}', 'd a4 a ~(a@{x,w}) x', 'd <.a32 6', 'd mp 7 2', 'd mp 5 8',
        'd a4 z (z@x)>~(z@{x,w}) w', 'd <.cs 10 1', 'd <.a32 11', 'd mp 12 3',
        'd <a6 13 y', 'd va8 y y x Vz:((z@y)>~(z@{x,w})) 0', 'd vc<.a30 15', 'd v<.cs 16 14',
        'd a4 z (z@w)>~(z@{x,w}) x', 'd <.cs 18 0', 'd <.a32 19', 'd mp 20 2',
        'd <a6 21 y', 'd va8 y y w Vz:((z@y)>~(z@{x,w})) 0', 'd vc<.a30 23', 'd v<.cs 24 22',
        'd v.|m 17 25', 'd v:d{..},<.<>1 y y x w', 'd v.t 27 26', 'd .m 28 9 x=w', 'm succCycle'
    ], [
        {start:0,title:'无序对非空',why:'把 P 代入 aReg。若 P 没有元素，取 a=x 就与 x 属于 P 矛盾。由此得到正则公理的后件。'},
        {start:10,title:'检查成员 x',why:'若 y=x，取 z=w。假设给出 w 属于 x，第二条成员规则又给出 w 属于 P，因此 y 与 P 不可能没有公共元素。'},
        {start:18,title:'检查成员 w 并合并两种情况',why:'若 y=w，公共元素就是 x。无序对定义穷尽了 y 的两种可能，合起来恰好否定了正则公理的后件。'}
    ]);

    sheet('后继相等时，原集合落在哪里', '由 $0 属于自己的单元素集，知道 $0 属于自己的后继。用等式把这个后继换成 $1 的后继，展开并集就得到两种可能。', [
        'hyp ($0U{$0})=($1U{$1})', 'd a7 $0', 'd <:d{.},<.<>2 1', 'd .|2 2 $0@$0',
        'd <:dU,<.<>2 3', 'd <<a8 0 4 0', 'd <:dU,<.<>1 5',
        'd .<>i $0@$1', 'd d{.} $0 $1', 'd .<>r| 7 8', 'd <<.<>1 9 6', 'm succEither'
    ]);
    sheet('假定原集合不同', '对后继等式的两个方向各用一次 succEither。排除相等的分支，就只剩 x 属于 w 和 w 属于 x。正则公理已经排除了这种情况。', [
        'hyp (xU{x})=(wU{w})', 'hyp ~(x=w)', 'd succEither 0', 'd .|s 2', 'd <:d|,<.<>1 3',
        'd mp 4 1', 'd .=s 0', 'd succEither 6', 'd .|s 7', 'd <:d|,<.<>1 8',
        'd >.=s w x', 'd <.a30 10', 'd mp 11 1', 'd mp 9 12', 'd succCycle 5 13', 'm succByCases'
    ]);
    sheet('消去反设并概括两个变量', '把两个假设依次收回。若 x≠w 能推出 x=w，就可以断定 x=w。最后把第二个约束变量 w 改回题面的 y。', [
        'd vv>>succByCases x w', 'd vvc<.mn 0', 'd v.Vcn 1 y'
    ]);
    if (pages.at(-1).results.at(-1) !== parts.at(-1).results.at(-1)) throw Error('后继单射验题不符');
    pages[0].tools = tools.map(id => [id]);
    pages[0].requires = [530];
    return pages;
}
