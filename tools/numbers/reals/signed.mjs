import {realAddZero,realNegation,realAssociativity,realCommutativity} from './additive.mjs';
import {scale,nonnegativeDistribution} from './distribute.mjs';

const real=['$x@R','$y@R','$z@R'],two=real.slice(0,2),one=real.slice(0,1);
const term=q=>q.text.slice(0,-2);
const at=(p,n,terms,...args)=>{
    let rule=p.ax(n);
    for(let i=1;i<terms.length;i++)rule=p.step('v'.repeat(i)+'.Vcn',[rule],'#arg'+i);
    return p.mp(p.spec(rule,...terms),...args);
};
const neg=(p,x)=>p.use('bRsub',p.ax('bRzero'),x);
const plus=(p,x,y)=>p.use('bRadd',x,y);
const times=(p,x,y)=>p.use('bRmul',x,y);
const eqPlus=(p,x,y)=>p.use('.=r+',x,y);
const assoc=(p,x,y,z)=>p.use('bRaddAssoc',x,y,z);
const comm=(p,x,y)=>p.use('bRaddComm',x,y);
const copy=(p,x)=>p.refl(term(x));
const opp=(p,eq)=>p.use('bDiffEq',p.refl('0r'),eq);
const flip=(p,x,y)=>p.use('bRflip',x,y);
const signs=(p,x,f,g)=>p.either(p.use('bRsign',x),f,g);

export function group(p){
    if(p.fs.deductions.bRdoubleNeg)return;
    realAddZero(p);realCommutativity(p);realAssociativity(p);realNegation(p);
    p.lemma('bRaddAssoc','对三个实数重新加括号','把已证的加法结合律用于任意三个实数。',
        real,'($x+$y)+$z=$x+($y+$z)',(...h)=>at(p,'bRaddAssocAll',['$x','$y','$z'],...h));
    p.lemma('bRzeroAdd','左边加零','交换两个加数，再消去右侧的零。',one,'0r+$x=$x',
        x=>p.trans(comm(p,p.ax('bRzero'),x),p.use('bRaddZero',x)));
    p.lemma('bRcancelPair','消去连续出现的一对相反数','把 x 和 −x 放进同一对括号，先让它们相加。',
        two,'($x+$y)+(0r-$y)=$x',(x,y)=>p.trans(assoc(p,x,y,neg(p,y)),
            eqPlus(p,copy(p,x),p.use('bRaddNeg',y)),p.use('bRaddZero',x)));
    p.lemma('bRcancel','等式两边消去同一加数','若 x+z=y+z，就在两边同加 −z。前表分别消去两对相反数。',
        [...real,'$x+$z=$y+$z'],'$x=$y',(x,y,z,e)=>p.trans(p.sym(p.use('bRcancelPair',x,z)),
            eqPlus(p,e,p.refl('0r-$z')),p.use('bRcancelPair',y,z)));
    p.lemma('bRoppUnique','和为零时，一个加数是另一个的相反数',
        '在 x+y=0 的两边加上 −y，左边留下 x，右边留下 −y。',
        [...two,'$x+$y=0r'],'$x=0r-$y',(x,y,e)=>p.trans(p.sym(p.use('bRcancelPair',x,y)),
            eqPlus(p,e,p.refl('0r-$y')),p.use('bRzeroAdd',neg(p,y))));
    p.lemma('bRdoubleNeg','取两次相反数回到原数','把 x+(−x)=0 中的第二个加数看成一个整体，应用相反数的唯一性。',
        one,'0r-(0r-$x)=$x',x=>p.sym(p.use('bRoppUnique',x,neg(p,x),p.use('bRaddNeg',x))));
    p.lemma('bRnegSum','和的相反数','把 (−x)+(−y) 与 x+y 相加。先消去 y 与 −y，再消去 x 与 −x，由唯一性得到结论。',
        two,'0r-($x+$y)=(0r-$x)+(0r-$y)',(x,y)=>{
            const a=neg(p,x),b=neg(p,y),s=plus(p,x,y);
            const cancel=p.trans(comm(p,b,s),p.use('bRcancelPair',x,y));
            const both=p.trans(assoc(p,a,b,s),eqPlus(p,copy(p,a),cancel),comm(p,a,x),p.use('bRaddNeg',x));
            return p.sym(p.use('bRoppUnique',plus(p,a,b),s,both));
        });
}

export function signedProducts(p){
    if(p.fs.deductions.bRmul)return;
    scale(p);group(p);
    p.lemma('bRsignPoint','负有理数若在 u 外面，−u 就非负',
        '取零分割中的任意点 k。若 i<0 且 i 在 u 外，则 i+k<0。以 i+k 为零分割的内点、i 为 u 的外点，相减得到 k。',
        ['u@R','i@0r','~i@u'],'0r-u>=0r',(u,h,no)=>{
            const zero=p.ax('bRzero'),z=p.ax('bQzero');
            const [i,lt]=p.split(p.to(p.spec(p.ax('bRzeroIn'),'i'),h),2);
            const out=p.back(p.spec(p.ax('bRcomplement'),'u','i'),p.and(i,no));
            const all=p.all('k',()=>p.assume('k@0r',k=>{
                const q=p.mp(p.spec(p.ax('bRmember'),'0r','k'),zero,k);
                const le=p.mp(p.use(':d|,<<.<>1',p.use('bQtotal',z,i)),lt);
                const less=p.rw(p.use('bQzeroAdd',q),p.back(p.use('bQrightShift',i,z,q),le));
                const down=p.right(p.left(p.mp(p.spec(p.ax('bRpoint'),'0r','k'),zero,k)));
                const inside=p.mp(p.spec(down,'i+k'),p.use('bQadd',i,q),less);
                return p.rw(p.use('bQundo',i,q),at(p,'bRsubPairAll',['0r','u','i+k','i'],zero,u,inside,out));
            }));
            const sub=p.back(p.ax('d<','0r','k','0r-u'),all);
            return p.back(p.ax('d>=','0r-u','0r'),p.back(p.call('dR<=',['0r','0r-u'],zero,neg(p,u)),sub));
        });
    p.lemma('bRsignChoice','实数与相反数中至少有一个非负',
        '若 −u 为负，上一表排除了零分割中的任何点在 u 外的可能。于是零分割包含在 u 中。',
        ['u@R'],'u>=0r|(0r-u)>=0r',u=>p.cases('(0r-u)>=0r',yes=>p.step('.|2',[yes],'u>=0r'),no=>{
            const all=p.all('i',()=>p.assume('i@0r',i=>p.absurd('i@u',h=>[p.use('bRsignPoint',u,i,h),no])));
            const sub=p.back(p.ax('d<','0r','i','u'),all);
            const ge=p.back(p.ax('d>=','u','0r'),p.back(p.call('dR<=',['0r','u'],p.ax('bRzero'),u),sub));
            return p.step('.|1',[ge],'(0r-u)>=0r');
        }));
    p.lemma('bRsign','判断实数的符号','当 x 为零时，两个分支都成立。证明只需其中一个。',
        one,'$x>=0r|(0r-$x)>=0r',x=>p.mp(p.spec(p.ax('v>bRsignChoice','u'),'$x'),x));
    p.lemma('bRflip','把一个因子的负号移到积外','两个等式分别对应第一个和第二个因子。用哪一个取决于要改变谁的符号。',
        two,'($x*$y=0r-(0r-$x)*$y)&($x*$y=0r-$x*(0r-$y))',(x,y)=>at(p,'dR*2',['$x','$y'],x,y));
    p.lemma('bRmulTyped','从内点判据中只取实数条件','先保留乘积的类型。这样代入含字母的式子时，不会碰到内点条件中另有用途的约束变量。',
        [],'Vu:Vv:(u@R>v@R>u>=0r>v>=0r>u*v@R)',()=>p.all('u',()=>p.all('v',()=>p.assume('u@R',u=>p.assume('v@R',v=>
            p.assume('u>=0r',a=>p.assume('v>=0r',b=>p.left(p.use('bScaleCut',u,v,a,b)))))))));
    p.lemma('bRmulLeft','第一个因子非负时，乘积是实数',
        '若第二个因子已经非负，就用乘积分割。否则先乘它的相反数，再取积的相反数。',
        [...two,'$x>=0r'],'$x*$y@R',(x,y,a)=>{
            const pair=(q,h)=>at(p,'bRmulTyped',['$x',term(q)],x,q,a,h);
            return signs(p,y,b=>pair(y,b),b=>p.rw(p.sym(p.right(flip(p,x,y))),neg(p,pair(neg(p,y),b))));
        });
    p.lemma('bRmul','两个实数的乘积仍是实数','检查第一个因子的符号。若换用其相反数，最后再给乘积取一次相反数。',
        two,'$x*$y@R',(x,y)=>signs(p,x,a=>p.use('bRmulLeft',x,y,a),
            a=>p.rw(p.sym(p.left(flip(p,x,y))),neg(p,p.use('bRmulLeft',neg(p,x),y,a)))));
}

const law='$x*($y+$z)=$x*$y+$x*$z';
const positive=[...real,'$x>=0r'];
const mult=(p,e,f)=>p.use('.=r*',e,f);
export function realDistribution(p){
    if(p.fs.deductions.bRdist)return;
    signedProducts(p);nonnegativeDistribution(p);
    const right=(x,y)=>p.right(flip(p,x,y)),left=(x,y)=>p.left(flip(p,x,y));
    const negSum=(y,z)=>p.use('bRnegSum',y,z);
    const positiveLaw=(...args)=>p.use('bRdistPositive',...args);
    p.lemma('bRdistReflect','把两个加数同时换成相反数',
        '若分配律对 −y 和 −z 成立，给等式两边同时取相反数。利用 −(y+z)=(−y)+(−z)，再把负号移回两个乘积。',
        [...real,'$x*((0r-$y)+(0r-$z))=$x*(0r-$y)+$x*(0r-$z)'],law,(x,y,z,e)=>{
            const expand=p.trans(mult(p,copy(p,x),negSum(y,z)),e);
            return p.trans(right(x,plus(p,y,z)),opp(p,expand),negSum(times(p,x,neg(p,y)),times(p,x,neg(p,z))),
                p.sym(eqPlus(p,right(x,y),right(x,z))));
        });
    p.lemma('bRdistSwap','交换加数','先交换括号里的两个加数，展开后再交换两个乘积。',
        [...real,'$x*($z+$y)=$x*$z+$x*$y'],law,(x,y,z,e)=>
            p.trans(mult(p,copy(p,x),comm(p,y,z)),e,comm(p,times(p,x,z),times(p,x,y))));
    p.lemma('bRdistReturn','已知和与第二项的相反数非负',
        '把 y 写成 (y+z)+(−z)。这两个加数都非负，可以使用已证的分配律。给两边的乘积再加上 xz，就消去多出的那一项。',
        [...positive,'($y+$z)>=0r','(0r-$z)>=0r'],law,(x,y,z,a,h,c)=>{
            const s=plus(p,y,z),w=neg(p,z),r=times(p,x,w);
            const e=p.trans(mult(p,copy(p,x),p.sym(p.use('bRcancelPair',y,z))),positiveLaw(x,s,w,a,h,c));
            return p.trans(p.sym(p.use('bRcancelPair',times(p,x,s),r)),p.sym(eqPlus(p,e,right(x,z))));
        });
    p.lemma('bRdistMixed','两个加数异号时，按和的符号选择方向',
        '设 y≥0 且 −z≥0。和非负时直接用上一表。若和的相反数非负，交换并取反，改用 −z、−y，最后撤回这两步。',
        [...positive,'$y>=0r','(0r-$z)>=0r'],law,(x,y,z,a,b,c)=>{
            const s=plus(p,y,z);
            return signs(p,s,h=>p.use('bRdistReturn',x,y,z,a,h,c),h=>{
                const v=neg(p,y),w=neg(p,z);
                const other=p.rw(comm(p,v,w),p.rw(negSum(y,z),h));
                const eq=p.use('bRdistReturn',x,w,v,a,other,p.rw(p.sym(p.use('bRdoubleNeg',y)),b,1));
                return p.use('bRdistReflect',x,y,z,p.use('bRdistSwap',x,v,w,eq));
            });
        });
    p.lemma('bRdistFactor','非负实数乘任意两个实数的和',
        '同为非负时直接展开。同为非正时同时取反。异号时把非负的加数放在前面。',
        positive,law,(x,y,z,a)=>signs(p,y,b=>signs(p,z,c=>positiveLaw(x,y,z,a,b,c),
            c=>p.use('bRdistMixed',x,y,z,a,b,c)),b=>signs(p,z,
            c=>p.use('bRdistSwap',x,y,z,p.use('bRdistMixed',x,z,y,a,c,b)),
            c=>p.use('bRdistReflect',x,y,z,positiveLaw(x,neg(p,y),neg(p,z),a,b,c)))));
    p.lemma('bRdist','去掉乘数的符号限制',
        '若 x 非正，先展开 (−x)(y+z)。把整个等式取反，再把每个乘积前的负号移入第一个因子。',
        real,law,(x,y,z)=>signs(p,x,a=>p.use('bRdistFactor',x,y,z,a),a=>{
            const u=neg(p,x),e=p.use('bRdistFactor',u,y,z,a);
            return p.trans(left(x,plus(p,y,z)),opp(p,e),negSum(times(p,u,y),times(p,u,z)),
                p.sym(eqPlus(p,left(x,y),left(x,z))));
        }));
}
export function exercise2848(p){
    realDistribution(p);
    return p.finish('收录实数乘法对加法的分配律','现在三个实数都不需要附加符号条件。',(...h)=>p.use('bRdist',...h));
}
