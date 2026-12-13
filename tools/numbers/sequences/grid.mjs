// For a fixed n the denominator is D=n+1 and the i-th point is s+i/D.
const integer=i=>'Z(('+i+',0))';
const denominator=integer('$n+1');
const fraction=(a,b=denominator)=>'Q(('+a+','+b+'))';
const offset=i=>fraction(integer(i));
const point=i=>'($s+'+offset(i)+')';
const mesh=fraction('+1');
const natural=['$s@Q','$n@N'];
const legal='Z\\{+0}';

export function grid(p){
    const zero=()=>p.ax('apn1'),one=()=>p.ax('.1@N');
    const z=i=>p.use('.@Z',i,zero());
    const plus=(a,b)=>p.use('.=r+',a,b);
    const times=(a,b)=>p.use('.=r*',a,b);
    const comm=(a,b)=>p.use('bZcomm',a,b);
    const mul=(a,b)=>p.use('bZmul',a,b);
    const numerator=(i,eq)=>p.rw(p.use('.=r()',eq,p.refl(denominator)),p.refl(fraction(i)),-1);
    const weight=n=>p.use('<<.+@N',n,one());
    const valid=n=>p.left(p.use('bBoundDen',n));
    const translate=(s,a,b,ab)=>p.to(p.use('bQaddShift',a,b,s),ab);

    p.lemma('bQgrid','每个网格点都属于 Q','下标 i 给出整数分子 (i,0)。分母 n+1 非零，故 i/(n+1) 是有理数，再加上起点 s 即可。',
        [...natural,'$i@N'],point('$i')+'@Q',(s,n,i)=>p.use('bQadd',s,p.use('bQin',z(i),valid(n))));
    p.lemma('bQgridZero','网格从 s 出发','第零个分数的分子是整数零。与 0/1 交叉相乘，两边都等于零，所以平移后的起点就是 s。',
        natural,point('0')+'=$s',(s,n)=>{
            const d=z(weight(n)),iz=p.ax('.+0@Z');
            const eq=p.use('bQeq',iz,p.ax('bDenOne'),iz,valid(n));
            const cross=p.trans(p.use('bZzeroMul',d),p.sym(p.use('bZoneMul',iz)));
            const value=p.trans(p.ax('dQ0'),p.back(eq,cross),numerator('+0',p.ax('dZ0')));
            return p.trans(plus(p.refl('$s'),p.sym(value)),p.use('bQaddComm',s,p.ax('bQzero')),p.use('bQzeroAdd',s));
        });

    p.lemma('bGridSum','同分母相加只需相加分子','把 a/d 与 1/d 相加，定义给出的分母是 d·d。用整数分配律验证交叉积相等，把结果写成 (a+1)/d。',
        ['$a@Z','$d@Z','$d@'+legal],fraction('$a++1','$d')+'='+fraction('$a','$d')+'+'+fraction('+1','$d'),
        (a,d,den)=>{
            const unit=p.ax('.+1@Z'),sum=p.use('bZadd',a,unit);
            const expand=p.use('bQpairAdd',a,den,unit,den);
            const other=p.use('bZadd',mul(a,d),mul(unit,d));
            const eq=p.use('bQeq',sum,den,other,p.use('bDenMul',den,den));
            const distribute=p.trans(p.use('bZdist',d,a,unit),plus(comm(d,a),comm(d,unit)));
            const cross=p.trans(comm(sum,mul(d,d)),p.use('bZassoc',d,d,sum),times(p.refl('$d'),distribute));
            return p.trans(p.back(eq,cross),p.sym(expand));
        });
    p.lemma('bGridSucc','把后继下标写成整数加一','整数代表 (i,0) 与 (1,0) 相加，得到 (i+1,0)，第一坐标就是 S(i)。',
        ['$i@N'],integer('S($i)')+'='+integer('$i')+'++1',i=>{
            const nz=zero(),add=p.use('bZpairAdd',i,nz,one(),nz);
            const change=p.use('.=r()',p.use('bBoundPlus',i),p.use('<d+1',nz));
            return p.sym(p.trans(plus(p.refl(integer('$i')),p.ax('dZ1')),p.rw(change,add,-1)));
        });
    p.lemma('bQgridStep','每走一步增加 1/(n+1)','把 S(i) 拆成 i+1，按共同分母拆开分数。用加法结合律把 s 与原来的偏移量合在一起。',
        [...natural,'$i@N'],point('S($i)')+'='+point('$i')+'+'+mesh,(s,n,i)=>{
            const den=valid(n),a=z(i),unit=p.ax('.+1@Z');
            const split=p.trans(numerator(integer('S($i)'),p.use('bGridSucc',i)),p.use('bGridSum',a,z(weight(n)),den));
            const assoc=p.use('bQaddAssoc',s,p.use('bQin',a,den),p.use('bQin',unit,den));
            return p.trans(plus(p.refl('$s'),split),p.sym(assoc));
        });

    const ij=['$i@N','$j@N','$i<=$j'];
    p.lemma('bQgridMono','网格点随下标单调不减','两个分数的正分母相同。把分子的不等式同乘该分母，就得到交叉积的不等式。最后在两边同加 s。',
        [...natural,...ij],point('$i')+'<='+point('$j'),(s,n,i,j,le)=>{
            const d=z(weight(n)),pos=p.use('bBoundDen',n),den=p.left(pos);
            const sign=p.use('bOrdNonneg',d,p.right(pos));
            const a=z(i),b=z(j);
            const scaled=p.use('bZscale',a,b,d,p.use('bBoundLe',i,j,le),sign);
            const compare=p.use('bOrdCompare',p.and(a,pos,p.refl(offset('$i'))),p.and(b,pos,p.refl(offset('$j'))));
            return translate(s,p.use('bQin',a,den),p.use('bQin',b,den),p.back(compare,scaled));
        });

    p.lemma('bGridMultiply','自然数乘积的整数代表','在整数乘法公式中，两对坐标的第二项都是零，所以第一项只留下自然数乘积，第二项仍是零。',
        ['$i@N','$j@N'],integer('$i')+'*'+integer('$j')+'='+integer('$i*$j'),(i,j)=>{
            const nz=zero(),formula=p.use('bZpairMul',i,nz,j,nz);
            const first=p.trans(plus(p.refl('$i*$j'),p.use('<d*1',nz)),p.use('<d+1',p.use('<<.*@N',i,j)));
            const second=p.trans(plus(p.use('<d*1',i),p.use('<.0*',j)),p.use('<d+1',nz));
            return p.rw(p.use('.=r()',first,second),formula,-1);
        });
    const index=k=>'('+k+'*($n+1))';
    const whole=k=>fraction(integer(k),'+1');
    p.lemma('bGridWhole','每隔 n+1 步正好走过一个单位','把 k 写成分母为一的分数，再把分子和分母同乘 n+1。所得分子正是网格下标 k·(n+1) 的整数代表。',
        ['$n@N','$k@N'],whole('$k')+'='+offset(index('$k')),(n,k)=>{
            const d=weight(n),a=z(k),num=z(p.use('<<.*@N',k,d));
            const eq=p.use('bQeq',a,p.ax('bDenOne'),num,valid(n));
            const cross=p.trans(p.use('bGridMultiply',k,d),p.sym(p.use('bZoneMul',num)));
            return p.back(eq,cross);
        });
    p.lemma('bGridReach','把自然数上界改写成网格上界','若 b−s 不超过自然数 k，在两边加回 s，再把 k 换成第 k·(n+1) 个网格点的偏移量。',
        [...natural,'$b@Q','$k@N','$b-$s<='+whole('$k')],'$b<='+point(index('$k')),(s,n,b,k,bound)=>{
            const rat=p.use('bQin',z(k),p.ax('bDenOne'));
            const order=translate(s,p.use('bQsub',b,s),rat,bound);
            const right=plus(p.refl('$s'),p.use('bGridWhole',n,k));
            return p.to(p.use('bZleCong',p.use('bQrestore',b,s),right),order);
        });
    // The output binder k must not capture a free k in the given s, n or b.
    const fresh=formula=>formula.replace(/\$[snb]/g,v=>'#nf('+v+',k)');
    const reach=k=>fresh('('+k+'@N&$b<='+point(k)+')');
    p.lemma('bQgridFar','等距网格可以达到任意给定的下界','对有理数 b−s 取自然数上界 #k。用 #k·(n+1) 见证存在的下标 k，对应的网格点至少等于 b。为免量词绑定参数中的 k，要求 k 在 s、n、b 中均不自由出现。',
        [...natural,'$b@Q'].map(fresh),'Ek:'+reach('k'),(s,n,b)=>{
            const large=p.use('bQboundNat',p.use('bQsub',b,s));
            return p.take(large,'#k',fact=>{
                const k=p.left(fact),at=p.use('<<.*@N',k,weight(n));
                const le=p.use('bGridReach',s,n,b,k,p.right(fact));
                return p.exists('k',reach('k'),fresh(index('#k')),p.and(at,le));
            });
        });
}
