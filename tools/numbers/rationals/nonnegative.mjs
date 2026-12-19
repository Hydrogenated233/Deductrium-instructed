import assert from 'node:assert/strict';
import {ASTMgr} from '../../../guided/engine/fs/astmgr.js';
import {ASTParser} from '../../../guided/engine/fs/astparser.js';
import {RuleParser} from '../../../guided/engine/fs/metarule.js';
import {context} from '../../fixtures/fs-fixtures.mjs';

const common=[
    'hyp','macro','mct','midt','mdt','mcmt','mcvt','.prop','.1st','kit+*',
    '1st','a7','a8','d{.}','d{@|}','dsub','peano','add-mul','d<=','natop',
    'dfZ','dZn','dZ*','dZ<=','dQn','dQ<=',
];
const setTools=['.zfc','aExt','andor','dE','d{..}','d()','d()pr','dX','dU','d{|@}','dZ'];
const prerequisites=['.Pr1','.Pr2','.Xi','.@Z','.{@|}cn'];

// 旧版 dZop 只给整数计算。若本工作台没有一并授权这五条已证宏，
// 从各自的旧证明体生成前置表。每一步仍须经过本题的规则查询和推理。
function foundations(fs,sheet,tight,ast){
    const rules=new RuleParser();
    const recorded=new Map();
    function rename([op,...children]){
        return children.length?[op,...children.map(rename)]:[recorded.get(op)??op];
    }
    function lemma(id,suffix,title,why){
        const source=fs.deductions[id],name='book2802'+suffix;
        assert(source.steps?.length,id);
        const inputs=source.conditions.map(tight);
        sheet(name,title,why,inputs,d=>{
            for(const [i,step] of source.steps.entries()){
                const rule=rules.stringify(rename(rules.parse(step.deductionIdx)));
                const refs=step.conditionIdxs.map(n=>n<0?inputs.length+i+n:n);
                const args=step.replaceValues.map(v=>tight(v).replace(/##(?=[a-z])/gi,'#').replace(/#{2,}/g,'#bookLocal1'));
                d(rule,...refs,...args);
            }
        });
        assert(ast.equal(fs.deductions[name].value,source.value),id);
        recorded.set(id,name);
        return name;
    }

    lemma('.{..}1','Left','把左边的元素放进无序对',
        '按无序对的定义，a∈{a,b} 只需 a=a 或 a=b。用自反性证左支。');
    lemma('.{.}=e','Singleton','从单元素集的相等读出元素相等',
        '若 {a}={b}，则 b 也属于 {a}，所以 b=a。反过来把 a=b 代入 {a}={a} 的右边。');
    lemma('.{..}2','Right','把右边的元素放进无序对',
        '证 b∈{a,b} 时用右支 b=b。后面需要分别取出无序对的两个元素。');
    lemma('.{.=..}','Collapse','无序对何时只有一个元素',
        '若 {a}={b,c}，把 b 和 c 各自属于右边的事实搬到左边，就得到 a=b 和 a=c。');
    lemma('.()1','First','相等的有序对有相同的第一坐标',
        '展开 (a,b)=(c,d)，左边的 {a} 必须等于右边的 {c} 或 {c,d}。两种情形都给出 a=c。');
    lemma('.{..}s','Swap','交换无序对中两个元素的位置',
        '任取 t，交换 t=a 或 t=b 的两支，便得到 t∈{b,a} 的条件。用外延公理把逐点互推变成集合相等。');
    lemma('.{..}i','Repeat','把 {a,a} 写成单元素集',
        '任取 t，条件 t=a 或 t=a 等价于 t=a。下一表会用到两项重合的情形。');
    lemma('.{..}t','Cancel','从 {a,b}={b,c} 推出 a=c',
        '若 a=b，左边只有 b，右边的 c 也得等于 b。若 a≠b，a 在右边只能等于 c。');
    lemma('.()2','Second','相等的有序对有相同的第二坐标',
        '先把两个第一坐标都写成 a。展开有序对，消去两边共有的 {a}，再从 {a,b}={a,d} 消去 a。');
    const first=lemma('.Pr1','Pr1','求 (a,b) 的第一投影',
        '以 a、b 为见证，说明这个对象确实是有序对。d()pr 将它写成两个投影组成的有序对，比较第一坐标。');
    const second=lemma('.Pr2','Pr2','求 (a,b) 的第二投影',
        '仍用 a、b 作见证，这次从有序对相等取出 b=Pr2((a,b))。调用这条宏时先填 b，再填 a。');
    const pair=lemma('.Xi','Pair','由两项的归属证明有序对属于直积',
        '固定 x∈A，先用 y∈B 证明 (x,y) 属于这一行。再用 x 证明这一行属于取并集的集合族，得到 (x,y)∈A×B。');
    lemma('.ext','Ext','给外延公理的检验变量换名',
        '要证明两个集合相等，检验元素可以另取名字 z。限制 #nf 要求 z 不在两个集合的表达式里自由出现。');
    lemma('.{|@}cn','Image','给像集的取值变量换名',
        '元素属于像集，等价于存在一个原像。给存在量词换名，便可在 Z 的定义里用局部变量代替 x。');
    const integer=lemma('.@Z','Integer','把自然数对送入整数集',
        '整数集是 N×N 在 Z 下的像。要证 Z((a,b))∈Z，原像就取 (a,b)。');
    const filter=lemma('.{@|}cn','Filter','给整数等价类里的筛选变量换名',
        '把筛选条件和变量一起换名。这样代入 (n,0) 时，定义里的 y 就不会约束 n 中的自由变量。');

    return [first,second,pair,integer,filter];
}

export function nonnegativeProof(q){
    if(q.sourceLine!==2802)return null;
    const pack=context(q,['dZop'],undefined,true);
    const ready=prerequisites.every(id=>pack.getDeduction(id)?.steps?.length);
    const tools=common.concat(ready?['dZop']:setTools);
    const gui=context(q,tools,undefined,true),fs=gui.formalSystem;
    const parser=new ASTParser(),ast=new ASTMgr();
    const tight=node=>parser.stringifyTight(node);
    const sheets=[];
    assert(gui.unlockedHyp&&gui.unlockedMacro);
    function sheet(name,title,why,inputs,prove){
        const commands=[],results=[];
        fs.propositions=[];
        for(const h of inputs){
            fs.addHypothese(parser.parse(h));
            commands.push('hyp '+h);
            results.push(tight(fs.propositions.at(-1).value));
        }
        function d(id,...args){
            const command=['d',id,...args].join(' ');
            try{
                const rule=gui.getDeduction(id);
                assert(rule,'未解锁 '+id);
                const n=rule.conditions.length;
                assert.equal(args.length,n+rule.replaceNames.length);
                fs.deduct({deductionIdx:id,conditionIdxs:args.slice(0,n),
                    replaceValues:args.slice(n).map(s=>parser.parse(String(s)))});
                commands.push(command);
                return results.push(tight(fs.propositions.at(-1).value))-1;
            }catch(error){
                throw Error(title+' 第 '+(results.length+1)+' 行 '+command+'\n'+error);
            }
        }
        prove(d);
        assert(!fs.deductions[name],name);
        fs.addMacro(name,'攻略*');
        gui.addToDeductions(name);
        commands.push('m '+name);
        results.push('录得 '+tight(fs.deductions[name].value));
        sheets.push({title,why,commands,results,tools:sheets.length?[]:tools.map(id=>[id])});
    }

    const [first,second,pair,integer,filter]=ready?prerequisites:foundations(fs,sheet,tight,ast);
    const z=n=>'Z(('+n+',0))';
    const nZ=z('$n');

    sheet('book2802Origin','用 (0,0) 检验 Z((n,0)) 是否为零',
        '把 (0,0) 代入 Z((n,0)) 的筛选条件。它本来就在 N×N 里，剩下的条件是 n+0=0+0，恰好等价于 n=0。',
        ['$n@N'],d=>{
            const nat0=d('apn1'),nn=d(pair,0,nat0),oo=d(pair,nat0,nat0);
            const renamed=d(':#:vc'+filter+',vc.=t',d('dfZ'),'#t');
            const def=d('mp',d('<a4',renamed,'($n,0)'),nn);
            const test=d('vd{@|}','#t','#t','NXN','Pr1(($n,0))+Pr2(#t)=Pr2(($n,0))+Pr1(#t)');
            let iff=d('<<a8',d('.=s',def),d('<a4',test,'(0,0)'),1);
            for(const eq of [d('.=s',d(first,'0','0')),d('.=s',d(second,'0','$n')),d('<d+1',nat0),
                d('.=s',d(second,'0','0')),d('.=s',d(first,'$n','0')),d('<d+1',0)]){
                iff=d('<<a8',eq,iff,-1);
            }
            const out=d('>.&2','(0,0)@NXN','$n=0');
            const into=d('c.&',d('<a1',oo,'$n=0'),d('.i','$n=0'));
            d('.<>t',iff,d('.<>',out,into));
        });

    sheet('book2802Den','非零自然数给出合法的分母',
        '若 Z((n,0))=+0，它和 +0 一样含有 (0,0)，上一表就给出 n=0。取逆否命题，再用单元素集和差集的定义将分母放入 Z∖{+0}。',
        ['$n@N','~$n=0'],d=>{
            const nat0=d('apn1');
            const test=d('<<.<>2',d('book2802Origin',nat0),d('a7','0'));
            const inZero=d('<<a8',d('.=s',d('dZ0')),test,-1);
            const transfer=d('a8','+0',nZ,'(0,0)@+0',1);
            const contains=d('mp',d('.cs',transfer),inZero);
            const isZero=d('.t',d('>.=s',nZ,'+0'),contains);
            const implies=d('.t',isZero,d('<.<>1',d('book2802Origin',0)));
            const ne=d('mp',d('<.a30',implies),1);
            const outside=d('<<.<>2',d('.<>rn',d('d{.}',nZ,'+0')),ne);
            const inside=d(integer,0,nat0);
            const diff=d('d\\','Z','#t','{+0}');
            const criterion=d('<a4',d('vd{@|}','#t','#t','Z','~#t@{+0}'),nZ);
            const member=d('<<.<>2',criterion,d('.&',inside,outside));
            d('<<a8',d('.=s',diff),member,-1);
        });

    sheet('book2802NatLe','零小于等于每个自然数',
        '按自然数次序的定义，0≤n 要求找到自然数 k 使 0+k=n。见证就取 n。把量词里的 z 换成局部名字，便可代入任意 n。',
        ['$n@N'],d=>{
            const def=d('<a4',d('d<='),'0');
            const local=d(':#:vcc.Ecn<>,vcc.<>t',def,'#k');
            const order=d('mp',d('mp',d('<a4',local,'$n'),d('apn1')),0);
            const witness=d('.Erp','#k@N&0+#k=$n','#k','$n');
            const exists=d('mp',witness,d('.&',0,d('<.0+',0)));
            d('<<.<>2',order,exists);
        });

    sheet('book2802ZLe','从 a≤b 得到 Z((a,0))≤Z((b,0))',
        '整数次序 dZ<= 要求比较两个交叉和。对 (a,0) 和 (b,0)，要证的是 a+0≤0+b。把两边的零加回已知的 a≤b，再用投影写出对应坐标。',
        ['$a@N','$b@N','$a<=$b'],d=>{
            const nat0=d('apn1');
            const order=d('<<dZ<=',d(pair,0,nat0),d(pair,1,nat0));
            const left=d('.=r+',d(first,'$a','0'),d(second,'0','$b'));
            const right=d('.=r+',d(second,'0','$a'),d(first,'$b','0'));
            const lhs=d('.=t',d('.=s',d('<d+1',0)),left);
            const rhs=d('.=t',d('.=s',d('<.0+',1)),right);
            const projected=d('<<a8',rhs,d('<<a8',lhs,2,1),-1);
            d('<<.<>2',order,projected);
        });

    sheet('book2802Product','计算 (a,0) 和 (b,0) 所代表的整数的积',
        '按 dZ*，第一坐标是 a·b+0·0，第二坐标是 a·0+0·b。先分别做乘法，再消去加法中的零，得到代表 (a·b,0)。',
        ['$a@N','$b@N'],d=>{
            const nat0=d('apn1');
            const product=d('<<dZ*',d(pair,0,nat0),d(pair,1,nat0));
            const a=d(first,'$a','0'),b=d(first,'$b','0');
            const za=d(second,'0','$a'),zb=d(second,'0','$b');
            const real=d('.=r+',d('.=r*',a,b),d('.=r*',za,zb));
            const cross=d('.=r+',d('.=r*',a,zb),d('.=r*',za,b));
            const crossZero=d('.=r+',d('<d*1',0),d('<.0*',1));
            const secondZero=d('.=t',d('.=t',d('.=s',cross),crossZero),d('<d+1',nat0));
            const simplified=d('<<a8',secondZero,product,-1);
            const ab=d('<<.*@N',0,1);
            const plusZero=d('.=r+',d('a7','$a*$b'),d('<d*1',nat0));
            const firstProduct=d('.=t',d('.=t',d('.=s',real),plusZero),d('<d+1',ab));
            d('<<a8',firstProduct,simplified,-1);
        });

    const one=z('1'),x=z('$x'),y=z('$y');
    const domain='ZX(Z\\{+0})';
    sheet('book2802TimesOne','整数乘一不改变自然数的值',
        '上一表把整数的积写成 Z((1·n,0))。把 1 写成 S(0)，用 .S* 得到 S(0)·n=0·n+n，再化简为 n。',
        ['$n@N'],d=>{
            const product=d('book2802Product',d('.1@N'),0);
            const step=d('<<.S*',d('apn1'),0);
            const unit=d('<<a8',d('.=s',d('d1')),step,1);
            const sum=d('<<a8',d('<.0*',0),unit,1);
            d('<<a8',d('.=t',sum,d('<.0+',0)),product,-1);
        });

    sheet('book2802Cross','用 x≥y 比较 1·y 与 1·x',
        '把 x≥y 读成 y≤x，提升到整数后，在两边分别补回因子 1。这就是比较 1/1 和 x/y 所需的交叉积不等式。',
        ['$x@N','$y@N','$x>=$y'],d=>{
            const le=d('<<.<>1',d('d>=','$x','$y'),2);
            const order=d('book2802ZLe',1,0,le);
            const lhs=d('<<a8',d('.=s',d('book2802TimesOne',1)),order,1);
            d('<<a8',d('.=s',d('book2802TimesOne',0)),lhs,-1);
        });

    sheet('book2802OnePair','核对 1/1 的分母',
        '分子和分母都取整数一。分母还得非零，用 1=S(0) 和后继不等于零证明 1≠0，再用分母引理。',
        [],d=>{
            const succ=d('<a4',d('apn3'),'0');
            const ne=d('<<a8',d('.=s',d('d1')),succ,1);
            const nat1=d('.1@N');
            d(pair,d(integer,nat1,d('apn1')),d('book2802Den',nat1,ne));
        });

    sheet('book2802Compare','从分母积和交叉乘积推出有理数次序',
        '对合法的 (a,b) 和 (c,d)，先用 b·d≥+0 确定不等号方向，再用 a·d≤b·c。dQ<= 把各项写成投影，所以这两处都要换回投影再代入。',
        ['($a,$b)@'+domain,'($c,$d)@'+domain,'$b*$d>=+0','$a*$d<=$b*$c'],d=>{
            const a=d(first,'$a','$b'),b=d(second,'$b','$a');
            const c=d(first,'$c','$d'),den=d(second,'$d','$c');
            const sign=d('<<a8',d('.=r*',b,den),2,1);
            const order=d('<<<dQ<=',0,1,sign);
            const left=d('<<a8',d('.=r*',a,den),3,1);
            const both=d('<<a8',d('.=r*',b,c),left,-1);
            d('<<.<>2',order,both);
        });

    sheet('guide2802','用 1/1 和 x/y 完成比较',
        '先用 y≠0 保证 x/y 有合法的分母。再把 0≤y 提升到整数，得到分母积 1·y≥+0。交叉积的比较用到 x≥y，所以 1/1≤x/y。最后用 dQ1 和 d>= 写成题目的形式。',
        ['$x@N','$y@N','$x>=$y','~$y=0'],d=>{
            const left=d('book2802OnePair');
            const nat0=d('apn1');
            const right=d(pair,d(integer,0,nat0),d('book2802Den',1,3));
            const order=d('book2802ZLe',nat0,1,d('book2802NatLe',1));
            const nonnegative=d('<<a8',d('.=s',d('dZ0')),order,1);
            const product=d('<<a8',d('.=s',d('book2802TimesOne',1)),nonnegative,-1);
            const sign=d('<<.<>2',d('d>=',one+'*'+y,'+0'),product);
            const le=d('book2802Compare',left,right,sign,d('book2802Cross',0,1,2));
            const repr=d('<<a8',d('dZ1'),d('dQ1'),0);
            const bound=d('<<a8',d('.=s',repr),le,1);
            d('<<.<>2',d('d>=','Q(('+x+','+y+'))','1q'),bound);
        });
    assert(ast.equal(fs.deductions.guide2802.value,parser.parse(q.target)),'2802 的前提或结论与题面不符');

    return sheets;
}
