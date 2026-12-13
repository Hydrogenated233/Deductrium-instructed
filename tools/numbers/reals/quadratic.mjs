import {den} from '../rationals/fractions.mjs';
import {representatives} from '../rationals/operations.mjs';
import {division} from './division.mjs';

const root='sqrt(2r)';
const form=(constant,coefficient)=>`(Q2R(${constant})+Q2R(${coefficient})*${root})`;
const represented=(value,constant,coefficient)=>`${constant}@Q&${coefficient}@Q&${value}=${form(constant,coefficient)}`;
const membership=value=>`Ex:Ey:(${represented(value,'x','y')})`;
const coefficients=['$a@Q','$b@Q','$c@Q','$d@Q'];
const reals=['$a@R','$b@R','$c@R','$d@R'];
const first=form('$a','$b'),second=form('$c','$d');
const embedSum=(p,left,right)=>p.use(p.fs.deductions.bQ2RAdd?'bQ2RAdd':'bookNumber2832',left,right);
const embedProduct=(p,left,right)=>p.use(p.fs.deductions.bQ2RMul?'bQ2RMul':'bookNumber2843',left,right);

function representation(p){
    if(p.fs.deductions.bQuadMake)return;
    p.lemma('bQuadRead','取出两个有理系数',
        '展开 Qsqrt2 的筛选条件。除了两项的系数，还要保留原数属于 R 这一条件。',
        [],`Va:(a@Qsqrt2<>(a@R&${membership('a')}))`,()=>p.all('a',()=>{
            const expand=p.use('.=r@',p.refl('a'),p.ax('dQsqrt2'));
            return p.use('.<>t',expand,p.ax('d{@|}','a','R',membership('a')));
        }));
    p.lemma('bQuadReal','两项之和是实数',
        '先把 a、b 分别嵌入 R，再验证 b√2 和 a+b√2 都属于 R。',
        coefficients.slice(0,2),`${first}@R`,(constant,coefficient)=>
            p.use('bRadd',p.use('bQ2R',constant),p.use('bRmul',p.use('bQ2R',coefficient),p.ax('bRootTwo'))));
    p.lemma('bQuadPair','用给定系数作见证',
        '给定 s 和 t，在内层取 y=t，在外层取 x=s。等式两边都是 s+t√2，所以只需自反律。',
        ['s@Q','t@Q'],`${form('s','t')}@Qsqrt2`,(constant,coefficient)=>{
            const value=form('s','t');
            const inner=p.exists('y',represented(value,'s','y'),'t',p.and(constant,coefficient,p.refl(value)));
            const outer=p.exists('x',`Ey:(${represented(value,'x','y')})`,'s',inner);
            return p.back(p.spec(p.ax('bQuadRead'),value),p.and(p.use('bQuadReal',constant,coefficient),outer));
        });
    p.lemma('bQuadMake','把任意有理表达式代入两个系数',
        '先概括 s、t，再代入系数。这样即使系数是和或积，也不用重新选取见证。',
        coefficients.slice(0,2),`${first}@Qsqrt2`,(constant,coefficient)=>
            p.mp(p.spec(p.step('v.Vcn',[p.ax('vv>>bQuadPair','s','t')],'#t'),'$a','$b'),constant,coefficient));
}

function rearrange(p){
    if(p.fs.deductions.bQuadGroup)return;
    if(!p.fs.deductions.bookNumber2834&&!p.fs.deductions.bRaddAssoc){
        p.lemma('bQuadAssoc','把实数加法结合律用于复合项',
            '先改名避开后两个量词，再代入三个加数。这样第三个加数也可以是一整个和式。',
            reals.slice(0,3),'($a+$b)+$c=$a+($b+$c)',(...facts)=>{
                const rule=p.step('vv.Vcn',[p.step('v.Vcn',[p.ax('bRaddAssocAll')],'#v')],'#r');
                return p.mp(p.spec(rule,'$a','$b','$c'),...facts);
            });
    }
    const association=p.fs.deductions.bookNumber2834?'bookNumber2834':p.fs.deductions.bRaddAssoc?'bRaddAssoc':'bQuadAssoc';
    p.lemma('bQuadGroup','交换中间两个加数',
        '把 (a+b)+(c+d) 写成 a+((b+c)+d)。只交换 b 和 c，再把括号放回去。',
        reals,'($a+$b)+($c+$d)=($a+$c)+($b+$d)',(left,middle,next,right)=>{
            const assoc=(one,two,three)=>p.use(association,one,two,three);
            const swap=p.use('.=r+',p.use('bRaddComm',middle,next),p.refl('$d'));
            const inner=p.trans(p.sym(assoc(middle,next,right)),swap,assoc(next,middle,right));
            return p.trans(assoc(left,middle,p.use('bRadd',next,right)),p.use('.=r+',p.refl('$a'),inner),
                p.sym(assoc(left,next,p.use('bRadd',middle,right))));
        });
    p.lemma('bQuadDist','从右边提出公因子',
        '先将 (a+b)c 换成 c(a+b)，按分配律展开，再把 c 换到两个乘积的右边。',
        reals.slice(0,3),'($a+$b)*$c=$a*$c+$b*$c',(left,right,factor)=>
            p.trans(p.use('bRmulComm',p.use('bRadd',left,right),factor),p.use('bRdist',factor,left,right),
                p.use('.=r+',p.use('bRmulComm',factor,left),p.use('bRmulComm',factor,right))));
}

function takePair(p,value,member,fn){
    const conditions=p.to(p.spec(p.ax('bQuadRead'),value),member);
    return p.take(p.right(conditions),'x',outer=>p.take(outer,'y',inner=>fn(...p.split(inner,3))));
}

const twoImage='Q2R(2q)=2r';
function binary(p,operation,rule){
    const addition=operation==='+';
    const label=addition?'和':'积',prefix=addition?'bQuadSum':'bQuadProduct';
    const congruence='.=r'+operation;
    const extra=addition?[]:[twoImage];
    p.lemma(prefix+'Right',`代回${label}中的第二个数`,
        '第一个数已写成 a+b√2。取出 v 的两个系数，算出结果后用等式换回 v，消去这两个临时变量。',
        ['a@Q','b@Q','v@Qsqrt2',...extra],`${form('a','b')}${operation}v@Qsqrt2`,(constant,coefficient,member,...images)=>
            takePair(p,'v',member,(other,next,equal)=>{
                const result=p.use(rule,constant,coefficient,other,next,...images);
                const change=p.use(congruence,p.refl(form('a','b')),equal);
                return p.rw(p.sym(change),result);
            }));
    p.lemma(prefix+'Left','消去第一个数的两个系数',
        '这次只拆开 u。上一表已经允许第二个数 v 是扩张中的任意元素。',
        ['u@Qsqrt2','v@Qsqrt2',...extra],`u${operation}v@Qsqrt2`,(left,right,...images)=>
            takePair(p,'u',left,(constant,coefficient,equal)=>{
                const all=p.ax('vvv' + '>'.repeat(3+extra.length)+prefix+'Right','a','b','v');
                const result=p.mp(p.spec(all,'x','y','v'),constant,coefficient,right,...images);
                return p.rw(p.sym(p.use(congruence,equal,p.refl('v'))),result);
            }));
    const specialize=(...facts)=>{
        const all=p.ax('vv'+'>'.repeat(facts.length)+prefix+'Left','u','v');
        return p.mp(p.spec(p.step('v.Vcn',[all],'#v'),'$x','$y'),...facts);
    };
    if(addition)return p.finish('二次扩张对加法封闭',
        '概括 u、v 后再代入题目的两个加数。整个证明只要求系数存在，不要求表示唯一。',specialize);
    p.lemma('bQuadProductAll','把乘法封闭性用于任意表达式',
        '概括 u 和 v，再把内层的 v 改成局部变量，避免代入第一个数时约束它的自由变量。',
        ['$x@Qsqrt2','$y@Qsqrt2',twoImage],'$x*$y@Qsqrt2',specialize);
}

export function exercise2844(p){
    representation(p);
    rearrange(p);
    p.lemma('bQuadAdd','把两项中的 √2 提出来',
        '交换中间两项后，常数项合成 a+c，另两项共用因子 √2。嵌入保持加法，故可取有理数 a+c 和 b+d 作新系数。',
        coefficients,`${first}+${second}@Qsqrt2`,(left,radical,right,other)=>{
            const [realLeft,realRadical,realRight,realOther]=[left,radical,right,other].map(fact=>p.use('bQ2R',fact));
            const sqrt=p.ax('bRootTwo');
            const grouped=p.use('bQuadGroup',realLeft,p.use('bRmul',realRadical,sqrt),realRight,p.use('bRmul',realOther,sqrt));
            const collect=p.trans(p.sym(p.use('bQuadDist',realRadical,realOther,sqrt)),
                p.use('.=r*',embedSum(p,radical,other),p.refl(root)));
            const sum=p.trans(grouped,p.use('.=r+',embedSum(p,left,right),collect));
            const member=p.use('bQuadMake',p.use('bQadd',left,right),p.use('bQadd',radical,other));
            return p.rw(p.sym(sum),member);
        });
    return binary(p,'+','bQuadAdd');
}

function literal(p,digit,rational){
    const cut=p.mp(p.spec(p.ax('dQ2R'),digit+'q'),rational);
    const rename=p.ax('.{@|}cn','a','x','Q',`a<=${digit}q&~a=${digit}q`);
    return p.trans(cut,rename,p.sym(p.ax('dR'+digit)));
}

const productConstant='($a*$c)+(($b*$d)*2q)',productCoefficient='($a*$d)+($b*$c)';

function multiplication(p){
    if(p.fs.deductions.bQuadMultiply)return;
    representation(p);
    rearrange(p);
    const plus=(left,right)=>p.use('.=r+',left,right),times=(left,right)=>p.use('.=r*',left,right);
    const add=(left,right)=>p.use('bRadd',left,right),mul=(left,right)=>p.use('bRmul',left,right);
    const assoc=(left,middle,right)=>p.use('bRmulAssoc',left,middle,right);
    p.lemma('bQuadTwo','二是有理数',
        '整数 +2 可以作分子，+1 非零，可以作分母。由分数 (+2,+1) 得到 2q 属于 Q。',
        [],'2q@Q',()=>p.rw(p.sym(p.ax('dQ2')),p.use('bQin',p.ax('.+2@Z'),p.ax('bDenOne'))));
    p.lemma('bQuadSwap','把乘积中间的因子移到末尾',
        '将 (ab)c 改写成 a(bc)，交换 b 和 c，再得到 (ac)b。稍后取 b=√2。',
        reals.slice(0,3),'($a*$b)*$c=($a*$c)*$b',(left,middle,right)=>
            p.trans(assoc(left,middle,right),times(p.refl('$a'),p.use('bRmulComm',middle,right)),
                p.sym(assoc(left,right,middle))));
    p.lemma('bQuadExpand','把四个乘积按对角线配对',
        '展开 (a+b)(c+d)。把第二行的 bc+bd 交换成 bd+bc，再交换中间两项。这样 ac 与 bd 在一起，ad 与 bc 在一起。',
        reals,'($a+$b)*($c+$d)=($a*$c+$b*$d)+($a*$d+$b*$c)',(left,radical,right,other)=>{
            const top=p.use('bRdist',left,right,other);
            const bottom=p.trans(p.use('bRdist',radical,right,other),
                p.use('bRaddComm',mul(radical,right),mul(radical,other)));
            return p.trans(p.use('bQuadDist',left,radical,add(right,other)),plus(top,bottom),
                p.use('bQuadGroup',mul(left,right),mul(left,other),mul(radical,other),mul(radical,right)));
        });
    p.lemma('bQuadSquare','两个根号相乘得到二',
        '先把 (a√2)(b√2) 写成 ((a√2)b)√2，再把两个 √2 放到同一对括号里，得到 (ab)·2。',
        reals.slice(0,2),`($a*${root})*($b*${root})=($a*$b)*2r`,(left,right)=>{
            const sqrt=p.ax('bRootTwo');
            return p.trans(p.sym(assoc(mul(left,sqrt),right,sqrt)),times(p.use('bQuadSwap',left,sqrt,right),p.refl(root)),
                assoc(mul(left,right),sqrt,sqrt),times(p.refl('$a*$b'),p.ax('bRootTwoSqReal')));
        });
    p.lemma('bQuadPolynomial','收集常数项和一次项',
        '把 b√2、d√2 代入四项展开式。对角线上的两项合成 ac+2bd，另两项分别化成 (ad)√2 和 (bc)√2。',
        reals,`($a+$b*${root})*($c+$d*${root})=($a*$c+($b*$d)*2r)+($a*$d+$b*$c)*${root}`,
        (left,radical,right,other)=>{
            const sqrt=p.ax('bRootTwo');
            const expanded=p.use('bQuadExpand',left,mul(radical,sqrt),right,mul(other,sqrt));
            const constant=plus(p.refl('$a*$c'),p.use('bQuadSquare',radical,other));
            const cross=plus(p.sym(assoc(left,other,sqrt)),p.use('bQuadSwap',radical,sqrt,right));
            const collect=p.sym(p.use('bQuadDist',mul(left,other),mul(radical,right),sqrt));
            return p.trans(expanded,plus(constant,p.trans(cross,collect)));
        });
    p.lemma('bQuadMultiply','把两个系数写回有理数层',
        '先用嵌入保乘法合并每一对有理因子。把 2r 换成 Q2R(2q) 后，常数项也能用嵌入保加法合并。',
        [...coefficients,twoImage],`${first}*${second}=${form(productConstant,productCoefficient)}`,(left,radical,right,other,image)=>{
            const expanded=p.use('bQuadPolynomial',...[left,radical,right,other].map(fact=>p.use('bQ2R',fact)));
            const two=p.ax('bQuadTwo');
            const product=(one,two)=>embedProduct(p,one,two);
            const rational=(one,two)=>p.use('bQmul',one,two);
            const pair=rational(radical,other);
            const twice=p.trans(times(product(radical,other),p.sym(image)),product(pair,two));
            const constant=p.trans(plus(product(left,right),twice),embedSum(p,rational(left,right),rational(pair,two)));
            const cross=p.trans(plus(product(left,other),product(radical,right)),
                embedSum(p,rational(left,other),rational(radical,right)));
            return p.trans(expanded,plus(constant,times(cross,p.refl(root))));
        });
}

function productClosure(p){
    if(p.fs.deductions.bQuadProductAll)return;
    multiplication(p);
    p.lemma('bQuadMulIn','验证乘积的两个系数都属于 Q',
        '四个系数和 2q 都是有理数。分别对 ac+2bd 和 ad+bc 使用有理数乘法、加法的封闭性，再代回乘积公式。',
        [...coefficients,twoImage],`${first}*${second}@Qsqrt2`,(left,radical,right,other,image)=>{
            const mul=(one,two)=>p.use('bQmul',one,two);
            const constant=p.use('bQadd',mul(left,right),mul(mul(radical,other),p.ax('bQuadTwo')));
            const cross=p.use('bQadd',mul(left,other),mul(radical,right));
            const equal=p.use('bQuadMultiply',left,radical,right,other,image);
            return p.rw(p.sym(equal),p.use('bQuadMake',constant,cross));
        });
    binary(p,'*','bQuadMulIn');
}

export function exercise2845(p){
    productClosure(p);
    return p.finish('二次扩张对乘法封闭',
        'Q2R(2q) 和 2r 都取严格小于 2q 的有理数。把筛选变量 a 改名为 x，便可把这个等式代入乘法规则。',
        (left,right)=>p.use('bQuadProductAll',left,right,literal(p,2,p.ax('bQuadTwo'))));
}

const opposite=value=>`(0q-${value})`;
const norm=(constant,coefficient)=>`(${constant}*${constant}+(${coefficient}*${opposite(coefficient)})*2q)`;
const conjugate=(constant,coefficient)=>form(constant,opposite(coefficient));
const inverseOf=value=>`Et:(t@Q&${value}*t=1q)`;

function rationalNorm(p){
    const zero=()=>p.ax('bQzero'),one=()=>p.ax('bQone'),two=()=>p.ax('bQuadTwo');
    const mul=(left,right)=>p.use('bQmul',left,right),times=(left,right)=>p.use('.=r*',left,right);
    const plus=(left,right)=>p.use('.=r+',left,right),comm=(left,right)=>p.use('bQmulComm',left,right);
    const assoc=(left,middle,right)=>p.use('bQmulAssoc',left,middle,right);
    const mulZero=fact=>p.trans(comm(fact,zero()),p.use('bQzeroMul',fact));
    const addZero=fact=>p.trans(p.use('bQaddComm',fact,zero()),p.use('bQzeroAdd',fact));
    p.lemma('bQuadInvQ','非零有理数有属于 Q 的逆元',
        '只知道某个 t 满足 ut=1 还不够，后面还要嵌入 t。取 u 的代表 m/n，用 u≠0 保证 m 可作分母，分别验证 n/m 属于 Q 和 u·(n/m)=1。',
        ['u@Q','~u=0q'],inverseOf('u'),(rational,nonzero)=>representatives(p,[rational],rep=>{
            const unequal=p.back(p.use('.<>rn',p.use('.=r=',rep.eq,p.refl('0q'))),nonzero);
            const denominator=p.use('bInvNum',rep.num,rep.valid,unequal);
            const [integer]=den(p,rep.b,rep.valid);
            const member=p.use('bQin',integer,denominator);
            const product=p.rw(rep.eq,p.use('bInvPair',rep.num,rep.valid,unequal),1);
            return p.exists('t','t@Q&u*t=1q',`Q((${rep.b},${rep.a}))`,p.and(member,product));
        }));
    p.lemma('bQuadNoRoot','有理数的平方不等于二',
        '在素数无有理平方根的结论中取 p=2，再把分数 (Z((2,0)),+1) 写回 2q。',
        ['$a@Q'],'~$a*$a=2q',rational=>{
            const nat=p.ax('.2@N'),bound=p.back(p.ax('d>=','2','2'),p.use('<.<=i',nat));
            const impossible=p.mp(p.spec(p.ax('bIrrRat'),'2','$a'),p.and(nat,p.ax('bIrrPrimeTwo'),bound,rational));
            const image=p.trans(p.ax('dQ2'),p.rw(p.ax('dZ2'),p.refl('Q((+2,+1))'),-1));
            return p.back(p.use('.<>rn',p.use('.=r=',p.refl('$a*$a'),image)),impossible);
        });
    p.lemma('bQuadQSwap','在三个有理因子中交换后两个',
        '把第二、第三个因子放进同一对括号，交换后还原括号。',
        coefficients.slice(0,3),'($a*$b)*$c=($a*$c)*$b',(left,middle,right)=>
            p.trans(assoc(left,middle,right),times(p.refl('$a'),comm(middle,right)),p.sym(assoc(left,right,middle))));
    p.lemma('bQuadQSquare','乘积的平方等于平方的积',
        '把 (at)(at) 写成 ((at)a)t，交换中间的 t 和 a，得到 (aa)(tt)。',
        coefficients.slice(0,2),'($a*$b)*($a*$b)=($a*$a)*($b*$b)',(left,right)=>
            p.trans(p.sym(assoc(mul(left,right),left,right)),times(p.use('bQuadQSwap',left,right,left),p.refl('$b')),
                assoc(mul(left,left),right,right)));
    p.lemma('bQuadRatio','若 b 可逆，a²=2b² 会给出二的有理平方根',
        '设 bt=1。给 a²=2b² 两边同乘 t²，得到 (at)²=2(bt)²=2。下一步将用 at 属于 Q 导出矛盾。',
        ['a@Q','b@Q','t@Q','a*a=(b*b)*2q','b*t=1q'],'(a*t)*(a*t)=2q',(left,right,inverse,equal,unit)=>{
            const product=p.trans(p.sym(p.use('bQuadQSquare',right,inverse)),times(unit,unit),p.use('bQmulOne',one()));
            return p.trans(p.use('bQuadQSquare',left,inverse),times(equal,p.refl('t*t')),
                p.use('bQuadQSwap',mul(right,right),two(),mul(inverse,inverse)),times(product,p.refl('2q')),
                comm(one(),two()),p.use('bQmulOne',two()));
        });
    p.lemma('bQuadVanish','方程 a²=2b² 只有零解',
        '若 b≠0，用 b 的有理逆元构造二的有理平方根。故 b=0，原式变成 a²=0。若 a≠0，同乘 a 的逆元又会得到 a=0。',
        ['a@Q','b@Q','a*a=(b*b)*2q'],'a=0q&b=0q',(left,right,equal)=>{
            const inverse=p.ax('v>>bQuadInvQ','u');
            const ratio=p.ax('vvv>>>>>bQuadRatio','a','b','t');
            const vanishes=p.absurd('b=0q',nonzero=>{
                const witness=p.mp(p.spec(inverse,'b'),right,nonzero);
                const result=p.take(witness,'t',entry=>{
                    const value=p.left(entry);
                    const square=p.mp(p.spec(ratio,'a','b','t'),left,right,value,equal,p.right(entry));
                    return p.step('.m',[square,p.use('bQuadNoRoot',mul(left,value))],'b=0q');
                });
                return [result,nonzero];
            });
            const square=p.trans(equal,times(p.trans(times(vanishes,p.refl('b')),p.use('bQzeroMul',right)),p.refl('2q')),
                p.use('bQzeroMul',two()));
            const constant=p.absurd('a=0q',nonzero=>{
                const witness=p.mp(p.spec(inverse,'a'),left,nonzero);
                const result=p.take(witness,'t',entry=>{
                    const value=p.left(entry);
                    return p.trans(p.sym(p.use('bQmulOne',left)),times(p.refl('a'),p.sym(p.right(entry))),
                        p.sym(assoc(left,left,value)),times(square,p.refl('t')),p.use('bQzeroMul',value));
                });
                return [result,nonzero];
            });
            return p.and(constant,vanishes);
        });
    p.lemma('bQuadCancel','同一个加数不可能有两个相反数',
        '若 a+c=0 且 b+c=0，把 a 写成 a+(c+b)。重新结合后只剩 b。',
        [...coefficients.slice(0,3),'$a+$c=0q','$b+$c=0q'],'$a=$b',(left,right,common,firstZero,secondZero)=>{
            const flipped=p.trans(p.use('bQaddComm',common,right),secondZero);
            return p.trans(p.sym(addZero(left)),plus(p.refl('$a'),p.sym(flipped)),p.sym(p.use('bQaddAssoc',left,common,right)),
                plus(firstZero,p.refl('$b')),p.use('bQzeroAdd',right));
        });
    p.lemma('bQuadNorm','共轭乘积的常数项为何不能为零',
        '令 u=0−b。由 b+u=0 得到 b²+bu=0，故 2b² 与 2bu 互为相反数。若 a²+2bu=0，就有 a²=2b²。',
        [coefficients[0],coefficients[1],`${norm('$a','$b')}=0q`],'$a*$a=($b*$b)*2q',(left,right,equal)=>{
            const negative=p.use('bQsub',zero(),right),square=mul(right,right),mixed=mul(right,negative);
            const cancel=p.trans(p.sym(p.use('bQdist',right,right,negative)),
                times(p.refl('$b'),p.use('bQrestore',zero(),right)),mulZero(right));
            const twice=p.trans(plus(comm(square,two()),comm(mixed,two())),p.sym(p.use('bQdist',two(),square,mixed)),
                times(p.refl('2q'),cancel),mulZero(two()));
            return p.use('bQuadCancel',mul(left,left),mul(square,two()),mul(mixed,two()),equal,twice);
        });
    p.lemma('bQuadCross','共轭乘积的根号项相消',
        '把 a(0−b)+ba 写成 a((0−b)+b)。括号里的和为零，所以 √2 的系数为零。',
        coefficients.slice(0,2),'$a*(0q-$b)+$b*$a=0q',(left,right)=>{
            const negative=p.use('bQsub',zero(),right);
            const cancel=p.trans(p.use('bQaddComm',negative,right),p.use('bQrestore',zero(),right));
            return p.trans(plus(p.refl('$a*(0q-$b)'),comm(right,left)),p.sym(p.use('bQdist',left,negative,right)),
                times(p.refl('$a'),cancel),mulZero(left));
        });
}

const zeroImage='Q2R(0q)=0r',images=`${zeroImage}&Q2R(1q)=1r&${twoImage}`;
const reciprocal=value=>`Ez:(z@Qsqrt2&${value}*z=1r)`;

function conjugation(p){
    const value=form('a','b'),size=norm('a','b'),conj=conjugate('a','b');
    const zero=()=>p.ax('bQzero');
    p.lemma('bQuadConstant','根号项为零时只剩常数项',
        '把 Q2R(0q) 换成 0r，用实数零乘 √2 得到零。再把加零的等式移回有理数层。',
        ['$a@Q',zeroImage],`${form('$a','0q')}=Q2R($a)`,(constant,image)=>{
            const vanish=p.trans(p.use('.=r*',image,p.refl(root)),p.use('bRzeroMul',p.ax('bRootTwo')),p.sym(image));
            const addZero=p.trans(p.use('bQaddComm',constant,zero()),p.use('bQzeroAdd',constant));
            const sum=p.trans(p.use('.=r+',p.refl('Q2R($a)'),vanish),embedSum(p,constant,zero()));
            return p.rw(addZero,sum,-1);
        });
    p.lemma('bQuadNonzero','非零除数的范数也非零',
        '记 y=a+b√2，范数（norm）为 N=a²−2b²。若 N=0，前面已证 a=b=0，于是 y=0，与题设矛盾。',
        ['a@Q','b@Q',`~${value}=0r`,zeroImage],`${size}@Q&~${size}=0q`,(left,right,nonzero,image)=>{
            const mul=(one,two)=>p.use('bQmul',one,two);
            const mixed=mul(right,p.use('bQsub',zero(),right));
            const member=p.use('bQadd',mul(left,left),mul(mixed,p.ax('bQuadTwo')));
            const impossible=p.contra(`${size}=0q`,equal=>{
                const both=p.use('bQuadVanish',left,right,p.use('bQuadNorm',left,right,equal));
                const collapsed=p.trans(p.use('bQuadConstant',zero(),image),image);
                return [p.rw(p.sym(p.right(both)),p.rw(p.sym(p.left(both)),collapsed,1),1),nonzero];
            });
            return p.and(member,impossible);
        });
    p.lemma('bQuadConjugate','除数与共轭相乘',
        '把共轭（conjugate）a−b√2 写成系数为 a 和 0−b 的一次式。代入乘法公式，根号项相消，常数项正是 N。',
        ['a@Q','b@Q',`${size}@Q`,zeroImage,twoImage],`${value}*${conj}=Q2R(${size})`,(left,right,member,image,two)=>{
            const negative=p.use('bQsub',zero(),right);
            const product=p.use('bQuadMultiply',left,right,left,negative,two);
            const reduced=p.rw(p.use('bQuadCross',left,right),product);
            return p.trans(reduced,p.use('bQuadConstant',member,image));
        });
    p.lemma('bQuadWitness','用共轭乘以范数的倒数',
        '已知 Nt=1 且 t 属于 Q。取 z=(a−b√2)·Q2R(t)。两个因子都在扩张中，所以 z 也在。把 yz 重新结合成 Q2R(N)·Q2R(t)，就得到 1r。',
        ['a@Q','b@Q',`${size}@Q`,'t@Q',`${size}*t=1q`,images],reciprocal(value),
        (left,right,member,inverse,unit,literals)=>{
            const [image,one,two]=p.split(literals,3),negative=p.use('bQsub',zero(),right);
            const embedded=p.rw(p.use('bQuadConstant',inverse,image),p.use('bQuadMake',inverse,zero()));
            const inside=p.use('bQuadProductAll',p.use('bQuadMake',left,negative),embedded,two);
            const regroup=p.use('bRmulAssoc',p.use('bQuadReal',left,right),p.use('bQuadReal',left,negative),p.use('bQ2R',inverse));
            const pair=p.use('bQuadConjugate',left,right,member,image,two);
            const product=p.trans(p.sym(regroup),p.use('.=r*',pair,p.refl('Q2R(t)')),
                p.rw(unit,embedProduct(p,member,inverse)),one);
            return p.exists('z',`z@Qsqrt2&${value}*z=1r`,`${conj}*Q2R(t)`,p.and(inside,product));
        });
    p.lemma('bQuadInvPair','为给定的一次式找逆元',
        '先证 N 是非零有理数，再选 t 使 Nt=1。上一表给出的结论只说逆元存在，不再含临时变量 t。',
        ['a@Q','b@Q',`~${value}=0r`,images],reciprocal(value),(left,right,nonzero,literals)=>{
            const [member,valid]=p.split(p.use('bQuadNonzero',left,right,nonzero,p.left(p.left(literals))),2);
            const inverse=p.mp(p.spec(p.ax('v>>bQuadInvQ','u'),size),member,valid);
            const witness=p.ax('v>>>>>>bQuadWitness','t');
            return p.take(inverse,'t',entry=>p.mp(p.spec(witness,'t'),left,right,member,p.left(entry),p.right(entry),literals));
        });
    p.lemma('bQuadInverse','扩张中每个非零元素都有逆元',
        '选取 v 的系数 x 和 y。把 v≠0 改写成 x+y√2≠0，找到逆元后再把 x+y√2 换回 v。',
        ['v@Qsqrt2','~v=0r',images],reciprocal('v'),(member,nonzero,literals)=>{
            const rule=p.ax('vv>>>>bQuadInvPair','a','b');
            return takePair(p,'v',member,(left,right,equal)=>{
                const valid=p.rw(equal,nonzero);
                return p.rw(p.sym(equal),p.mp(p.spec(rule,'x','y'),left,right,valid,literals));
            });
        });
}

export function exercise2846(p){
    productClosure(p);
    rationalNorm(p);
    conjugation(p);
    division(p);
    p.lemma('bQuadDivide','用实数除法识别商',
        '取扩张中的 z 使 vz=1。由成员条件分别取出 u、v、z 属于 R。用 v≠0 和 vz=1 得到 u/v=uz，右边已由乘法封闭性保证属于扩张。',
        ['u@Qsqrt2','v@Qsqrt2','~v=0r',images],'u/v@Qsqrt2',(left,right,nonzero,literals)=>{
            const real=(term,fact)=>p.left(p.to(p.spec(p.ax('bQuadRead'),term),fact));
            const numerator=real('u',left),denominator=real('v',right),two=p.right(literals);
            const inverse=p.use('bQuadInverse',right,nonzero,literals);
            return p.take(inverse,'z',entry=>{
                const member=p.left(entry);
                const quotient=p.use('bRdivSolve',numerator,denominator,real('z',member),nonzero,p.right(entry));
                return p.rw(p.sym(quotient),p.use('bQuadProductAll',left,member,two));
            });
        });
    return p.finish('二次扩张对非零除法封闭',
        '分别核对有理数零、一、二的嵌入，再代入被除数和除数。只要求除数非零，被除数可以为零。',
        (left,right,nonzero)=>{
            const literals=p.and(literal(p,0,p.ax('bQzero')),literal(p,1,p.ax('bQone')),literal(p,2,p.ax('bQuadTwo')));
            const all=p.step('v.Vcn',[p.ax('vv>>>>bQuadDivide','u','v')],'#v');
            return p.mp(p.spec(all,'$x','$y'),left,right,nonzero,literals);
        });
}
