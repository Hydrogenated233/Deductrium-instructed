import {denom,den} from './fractions.mjs';
import {representatives} from './operations.mjs';

const naturals=['$a@N','$b@N'];
const radicand='Q((Z((p,0)),+1))';
const primeFacts='p@N&Prime(p)&p>=2';
const whole='a*a=Z((p,0))*(b*b)';
const frac='Q((a,b))*Q((a,b))='+radicand;

export function irrational(p){
    const zero=()=>p.ax('apn1');
    const product=(left,right)=>p.use('<<.*@N',left,right);
    const times=(left,right)=>p.use('.=r*',left,right);
    const plus=(left,right)=>p.use('.=r+',left,right);
    const square=eq=>times(eq,eq);
    p.lemma('bIrrProd','把自然数的积写成整数',
        '用 (a,0) 和 (b,0) 代表两个自然数。乘积的第一坐标是 ab+0，第二坐标是 0+0。',
        naturals,'Z(($a,0))*Z(($b,0))=Z(($a*$b,0))',(na,nb)=>{
            const expand=p.use('bZpairMul',na,zero(),nb,zero());
            const head=p.trans(plus(p.refl('$a*$b'),p.ax('.0*0')),p.use('<d+1',product(na,nb)));
            const tail=p.trans(plus(p.use('<d*1',na),p.use('<.0*',nb)),p.ax('.0+0'));
            return p.rw(p.use('.=r()',head,tail),expand,-1);
        });
    p.lemma('bIrrNat','从整数等式读回自然数等式',
        '代表 (a,0) 与 (b,0) 等价，表示 a+0=0+b。两边各去掉一个零。',
        [...naturals,'Z(($a,0))=Z(($b,0))'],'$a=$b',(na,nb,eq)=>{
            const cross=p.to(p.use('bZpairEq',na,zero(),nb,zero()),eq);
            return p.trans(p.sym(p.use('<d+1',na)),cross,p.use('<.0+',nb));
        });
    p.lemma('bIrrFlip','交换代表的两项不改变平方',
        '把 (a,b) 换成 (b,a)，平方的两个坐标从 a²+b²、ab+ba 变为 b²+a²、ba+ab。每个坐标只交换了一次加数。',
        naturals,'Z(($a,$b))*Z(($a,$b))=Z(($b,$a))*Z(($b,$a))',(na,nb)=>{
            const head=p.use('<<.+s',product(na,na),product(nb,nb));
            const tail=p.use('<<.+s',product(na,nb),product(nb,na));
            const expand=p.use('bZpairMul',na,nb,na,nb);
            return p.trans(p.rw(p.use('.=r()',head,tail),expand,-1),p.sym(p.use('bZpairMul',nb,na,nb,na)));
        });
    p.lemma('bIrrGap','用两坐标的差计算平方',
        '已知 b+k=a，故 (a,b) 与 (k,0) 的交叉和相等。用后者自乘，便得到 (k²,0)。',
        [...naturals,'$k@N','$b+$k=$a'],'Z(($a,$b))*Z(($a,$b))=Z(($k*$k,0))',(na,nb,nk,gap)=>{
            const equal=p.back(p.use('bZpairEq',na,nb,nk,zero()),p.trans(p.use('<d+1',na),p.sym(gap)));
            return p.trans(square(equal),p.use('bIrrProd',nk,nk));
        });
    const abs='k@N&z*z=Z((k*k,0))';
    p.lemma('bIrrAbs','每个整数的平方都来自自然数的平方',
        '取 z 的一个代表。把较大的坐标写成较小的坐标加 k。若较大的在第二项，就先交换两项，平方仍是原来的值。',
        ['z@Z'],'Ek:('+abs+')',integer=>{
            const image=p.rw(p.ax('dZ'),integer);
            const exists=p.to(p.ax('d{|@}','z','x','NXN','Z(x)'),image);
            return p.take(exists,'t',entry=>{
                const fields=p.to(p.ax('.X','t','N','N'),p.left(entry));
                const [na,nb]=p.split(p.right(fields),2);
                const rep=p.trans(p.sym(p.right(entry)),p.rw(p.left(fields),p.refl('Z(t)'),-1));
                const squared=square(rep);
                function gap(large,small,nl,ns,order,eq){
                    const rule=p.mp(p.spec(p.ax('d<='),small,large),ns,nl);
                    return p.take(p.to(rule,order),'k',fact=>{
                        const nk=p.left(fact);
                        const result=p.trans(eq,p.use('bIrrGap',nl,ns,nk,p.right(fact)));
                        return p.exists('k',abs,'k',p.and(nk,result));
                    });
                }
                return p.either(p.use('<<.<=|>=',nb,na),
                    le=>gap('Pr1(t)','Pr2(t)',na,nb,le,squared),
                    le=>gap('Pr2(t)','Pr1(t)',nb,na,le,p.trans(squared,p.use('bIrrFlip',na,nb))));
            });
        });
    const universal=fn=>p.all('p',()=>p.all('a',()=>p.all('b',fn)));
    const naturalData=primeFacts+'&a@N&b@N&~Z((b*b,0))=+0';
    const embedded='Z((a*a,0))=Z((p,0))*Z((b*b,0))';
    p.lemma('bIrrNoNat','将整数方程还原成自然数方程',
        '若 b 为零，代表 (b²,0) 就是整数零。排除这种情况后，把右边的乘积合成 (pb²,0)。两边相等就会给出已经排除的 a²=pb²。',
        [],'Vp:Va:Vb:(('+naturalData+')>~'+embedded+')',()=>universal(()=>p.assume(naturalData,data=>{
            const [np,prime,bound,na,nb,nz]=p.split(data,6);
            const pos=p.contra('b=0',empty=>{
                const pair=p.use('.=r()',p.trans(square(empty),p.ax('.0*0')),p.refl('0'));
                return [p.sym(p.rw(p.sym(pair),p.ax('dZ0'),-1)),nz];
            });
            const denied=p.use('bNoSquare',np,prime,bound,na,nb,pos);
            const aa=product(na,na),bb=product(nb,nb);
            return p.contra(embedded,eq=>[
                p.use('bIrrNat',aa,product(np,bb),p.trans(eq,p.use('bIrrProd',np,bb))),denied]);
        })));
    const integerData=primeFacts+'&a@Z&b@Z&~b*b=+0';
    p.lemma('bIrrNoZ','整数分子和分母不必同号',
        '分别为整数 a、b 选取自然数 k、j，使平方不变。把 b² 非零的条件也换成关于 j² 的说法，便可以用自然数方程的结论。',
        [],'Vp:Va:Vb:(('+integerData+')>~'+whole+')',()=>{
            const rule=p.ax('v>bIrrAbs','z'),natural=p.ax('bIrrNoNat');
            return universal(()=>p.assume(integerData,data=>{
                const [prime,num,base,nz]=p.split(data,4);
                const top=p.mp(p.spec(rule,'a'),num),bottom=p.mp(p.spec(rule,'b'),base);
                return p.take(top,'k',first=>p.take(bottom,'j',second=>{
                    const [na,aa]=p.split(first,2),[nb,bb]=p.split(second,2);
                    const distinct=p.rw(bb,nz);
                    const denied=p.mp(p.spec(natural,'p','k','j'),p.and(prime,na,nb,distinct));
                    return p.rw(p.sym(aa),p.rw(p.sym(bb),denied));
                }));
            }));
        });
    const valid='p@N&a@Z&b@'+denom+'&b*b@'+denom;
    p.lemma('bIrrFrac','分数平方后交叉相乘',
        '数对 (a²,b²) 属于它自己代表的分数。若 (a/b)²=p/1，这一对也在 p/1 中。成员条件给出 p·b²=1·a²，去掉因子一即可。',
        [],'Vp:Va:Vb:(('+valid+')>('+frac+'>'+whole+'))',()=>universal(()=>p.assume(valid,data=>{
            const [np,num,base,bb]=p.split(data,4);
            const squared=p.use('bQpairMul',num,base,num,base);
            const aa=p.use('bZmul',num,num);
            const [bottom]=den(p,'(b*b)',bb);
            const member=p.back(p.use('bQpair',aa,bb,aa,bb),p.use('bZcomm',aa,bottom));
            const test=p.use('bQpair',p.use('.@Z',np,zero()),p.ax('bDenOne'),aa,bb);
            const unit=p.use('bZoneMul',aa);
            return p.assume(frac,eq=>{
                const change=p.use('.=r@',p.refl('(a*a,b*b)'),p.trans(p.sym(squared),eq));
                const cross=p.to(test,p.to(change,member));
                return p.sym(p.trans(cross,unit));
            });
        })));
    const rationalData=primeFacts+'&x@Q';
    p.lemma('bIrrRat','有理数的平方不等于素数',
        '任取 x 的一个代表 a/b。分母 b 非零，故 b² 也是合法分母。若 x²=p/1，交叉相乘会给出 a²=pb²，与整数方程的结论矛盾。',
        [],'Vp:Vx:(('+rationalData+')>~x*x='+radicand+')',()=>{
            const integer=p.ax('bIrrNoZ'),cross=p.ax('bIrrFrac');
            const squared=p.all('b',()=>p.assume('b@'+denom,base=>p.use('bDenMul',base,base)));
            return p.all('p',()=>p.all('x',()=>p.assume(rationalData,data=>{
                const [np,prime,bound,rational]=p.split(data,4);
                return representatives(p,[rational],rep=>{
                    const bb=p.mp(p.spec(squared,rep.b),rep.valid);
                    const [base]=den(p,rep.b,rep.valid),[,nz]=den(p,rep.b+'*'+rep.b,bb);
                    const no=p.mp(p.spec(integer,'p',rep.a,rep.b),p.and(np,prime,bound,rep.num,base,nz));
                    const test=p.mp(p.spec(cross,'p',rep.a,rep.b),p.and(np,rep.num,rep.valid,bb));
                    const same=square(rep.eq);
                    return p.contra('x*x='+radicand,eq=>[p.mp(test,p.trans(same,eq)),no]);
                });
            })));
        });
    function noRoot(rule,term,target,np,prime,bound){
        const root='x@Q&x*x='+target;
        const fixed=p.spec(rule,term);
        const all=p.all('x',()=>p.contra(root,entry=>[
            p.right(entry),p.mp(p.spec(fixed,'x'),p.and(np,prime,bound,p.left(entry)))]));
        return p.back(p.ax('.nEVn','x',root),all);
    }
    if(p.q.sourceLine===2814)return p.finish('任意素数的平方根都不是有理数',
        '从素数定义取出 p 是自然数这一条件。对每个有理数 x，上一条引理排除了 x²=p/1，所以不存在这样的 x。',()=>{
            const rule=p.ax('bIrrRat');
            return p.all('p',()=>p.assume('Prime(p)&p>=2',data=>{
                const prime=p.left(data),np=p.left(p.to(p.spec(p.ax('dPrime'),'p'),prime));
                return noRoot(rule,'p',radicand,np,prime,p.right(data));
            }));
        });
    if(p.q.sourceLine===2813)return;
    if(![2810,2812,2846].includes(p.q.sourceLine))throw Error('不支持的题号 '+p.q.sourceLine);
    p.lemma('bIrrTwoFactor','找出二的真因子',
        '若 ab=2，则 a、b 都不是零。写 b=S(k)，便有 2=ak+a，所以 a≤2。又知 a≠2，故 1≤a<2，只能有 a=1。',
        [...naturals,'$a*$b=2','~$a=2'],'$a=1',(na,nb,eq,different)=>{
            const one=p.ax('.1@N'),two=p.ax('.2@N');
            const nonzero=p.rw(p.sym(p.ax('d2')),p.spec(p.ax('apn3'),'1'));
            const first=p.contra('$a=0',empty=>[
                p.trans(p.sym(eq),times(empty,p.refl('$b')),p.use('<.0*',nb)),nonzero]);
            const second=p.contra('$b=0',empty=>[
                p.trans(p.sym(eq),times(p.refl('$a'),empty),p.use('<d*1',na)),nonzero]);
            const lower=p.absurd('1<=$a',less=>[
                p.sym(p.use('bPrNext',zero(),na,p.use('bPrZero',na),p.rw(p.ax('d1'),less,1))),first]);
            const pred=p.step('vcc.Ecn',[p.ax('.pred')],'#k');
            const upper=p.take(p.mp(p.spec(pred,'$b'),nb,second),'#k',entry=>{
                const nk=p.right(entry),ak=product(na,nk);
                const sum=p.trans(p.use('<<.+s',na,ak),p.sym(p.use('<<d*2',na,nk)),
                    times(p.refl('$a'),p.sym(p.left(entry))),eq);
                return p.to(p.use('bZleCong',p.refl('$a'),sum),p.use('<<.<=+',na,ak));
            });
            const strict=p.contra('2<=$a',le=>[p.use('<<<<.<=s',na,two,upper,le),different]);
            return p.sym(p.use('bPrNext',one,na,lower,p.rw(p.ax('d2'),strict,1)));
        });
    p.lemma('bIrrPrimeTwo','二是素数',
        '定义中禁止出现一个因子 x，既不等于 1 也不等于 2。若有这样的 x，取出另一个因子 y，前一条引理就给出 x=1。',
        [],'Prime(2)',()=>{
            const other='x@N&~x=1&~x=2&Ey:(y@N&x*y=2)';
            const all=p.all('x',()=>p.contra(other,fact=>{
                const [nx,notOne,notTwo,exists]=p.split(fact,4);
                const unit=p.take(exists,'y',entry=>p.use('bIrrTwoFactor',nx,p.left(entry),p.right(entry),notTwo));
                return [unit,notOne];
            }));
            const none=p.back(p.ax('.nEVn','x',other),all);
            return p.back(p.spec(p.ax('dPrime'),'2'),p.and(p.ax('.2@N'),none));
        });
    if(p.q.sourceLine!==2810)return;
    return p.finish('二的平方根不是有理数',
        '将 p 取为 2。用整数 +2 的代表 (2,0) 和有理数 2q 的代表 (+2,+1)，把结论写回题面。',()=>{
            const two=p.ax('.2@N'),bound=p.back(p.ax('d>=','2','2'),p.use('<.<=i',two));
            const none=noRoot(p.ax('bIrrRat'),'2','Q((Z((2,0)),+1))',two,p.ax('bIrrPrimeTwo'),bound);
            return p.rw(p.sym(p.ax('dQ2')),p.rw(p.sym(p.ax('dZ2')),none));
        });
}
