import {representatives} from './operations.mjs';
import {denom,den} from './fractions.mjs';

const rep=(a,b,x)=>'('+a+'@Z&('+b+'@'+denom+'&~'+b+'<=+0)&Q(('+a+','+b+'))='+x+')';
const inputs=['$x@Q','$y@Q','$z@Q'];
const first=rep('$a','$b','$x'),second=rep('$c','$d','$y'),third=rep('$e','$f','$z');
function normalized(p,facts,name){
    return representatives(p,facts,(...entries)=>p.use(name,...entries.map(entry=>{
        const square=p.use('bOrdSquare',entry.num,entry.valid);
        return p.and(p.left(square),p.trans(p.right(square),entry.eq));
    })));
}

export function ring(p){
    if(p.fs.deductions.bQdist)return;
    const mul=(x,y)=>p.use('.=r*',x,y);
    const base=(sign,b)=>den(p,b,p.left(sign))[0];
    const product=(x,y)=>p.use('bRingMul',x,y);
    const commute=(x,y)=>p.use('bZcomm',x,y);
    const group=(x,y,z)=>p.use('bZassoc',x,y,z);
    p.lemma('bRingMul','把两个分数的乘积写成正分母代表',
        '把分子和分母分别相乘。正分母的乘积仍然为正，下一次相乘或相加时可以继续用这个代表。',
        [first,second],rep('($a*$c)','($b*$d)','($x*$y)'),(x,y)=>{
            const [a,b,l]=p.split(x,3),[c,d,r]=p.split(y,3);
            const pair=p.use('bQpairMul',a,p.left(b),c,p.left(d));
            return p.and(p.use('bZmul',a,c),p.use('bOrdBaseMul',b,d),p.trans(p.sym(pair),mul(l,r)));
        });
    p.lemma('bRingSwap','交换两个分数因子','交换整数分子和分母里的两个因子，代表的两个坐标就完全一致了。',
        [first,second],'$x*$y=$y*$x',(x,y)=>{
            const [a,b]=p.split(x,3),[c,d]=p.split(y,3);
            const eq=p.use('.=r()',commute(a,c),commute(base(b,'$b'),base(d,'$d')));
            return p.trans(p.sym(p.rw(eq,p.right(product(x,y)),1)),p.right(product(y,x)));
        });
    p.lemma('bQmulComm','有理数乘法交换律','分别选取两个正分母代表。交换因子得到的等式只涉及有理数本身。',
        inputs.slice(0,2),'$x*$y=$y*$x',(...facts)=>normalized(p,facts,'bRingSwap'));
    p.lemma('bRingGroup','把三个分数的乘积重新分组',
        '左右两种乘法的分子分别是 (ac)e 和 a(ce)，分母分别是 (bd)f 和 b(df)。两个坐标都用整数乘法结合律。',
        [first,second,third],'($x*$y)*$z=$x*($y*$z)',(x,y,z)=>{
            const [a,b]=p.split(x,3),[c,d]=p.split(y,3),[e,f]=p.split(z,3);
            const eq=p.use('.=r()',group(a,c,e),group(base(b,'$b'),base(d,'$d'),base(f,'$f')));
            return p.trans(p.sym(p.rw(eq,p.right(product(product(x,y),z)),1)),p.right(product(x,product(y,z))));
        });
    p.lemma('bQmulAssoc','有理数乘法结合律','把三个有理数换成正分母代表，用上表的坐标等式消去括号的差别。',
        inputs,'($x*$y)*$z=$x*($y*$z)',(...facts)=>normalized(p,facts,'bRingGroup'));
    p.lemma('bRingLike','当两个加数同分母时分配乘法',
        '先相加再乘和先乘再相加的分母都是 bd。只须对分子用整数分配律 a(c+e)=ac+ae。',
        [first,second,rep('$e','$d','$z')],'$x*($y+$z)=$x*$y+$x*$z',(x,y,z)=>{
            const add=(a,b)=>p.use('bSumLike',a,b);
            const eq=p.use('bZdist',...[x,y,z].map(h=>p.left(p.left(h))));
            return p.trans(p.sym(p.rw(eq,p.right(product(x,add(y,z))),1)),p.right(add(product(x,y),product(x,z))));
        });
    p.lemma('bRingDist','只给两个加数通分','把 y 和 z 的分母同化为 df，乘数 x 保持不动。这样同分母情形可以直接使用。',
        [first,second,third],'$x*($y+$z)=$x*$y+$x*$z',(x,y,z)=>{
            const d=p.right(p.left(y)),f=p.right(p.left(z)),both=p.use('bOrdBaseMul',d,f);
            const u=base(d,'$d'),v=base(f,'$f');
            return p.use('bRingLike',x,p.use('bSumGrow',y,v,both,p.refl('$d*$f')),p.use('bSumGrow',z,u,both,commute(v,u)));
        });
    p.lemma('bQdist','有理数乘法对加法的分配律','给三个有理数各取一个正分母代表，再应用刚才的通分结论。',
        inputs,'$x*($y+$z)=$x*$y+$x*$z',(...facts)=>normalized(p,facts,'bRingDist'));
}
