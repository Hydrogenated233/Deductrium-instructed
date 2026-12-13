// A pair represents a rational only if its second coordinate is nonzero.
export const denom='Z\\{+0}',domain='ZX('+denom+')';
const vars=['$a','$b','$c','$d'];
const [a,b,c,d]=vars, pair=(x,y)=>'('+x+','+y+')',q=(x,y)=>'Q('+pair(x,y)+')';
const integers=vars.map(x=>x+'@Z');
const legal=[a+'@Z',b+'@'+denom,c+'@Z',d+'@'+denom];
const equal=q(a,b)+'='+q(c,d),cross='$a*$d=$b*$c';
const term=r=>r.text.slice(0,-2);
export function fractions(p){
    const times=(x,y)=>p.use('.=r*',x,y);
    p.lemma('bDen','非零分母的两个条件','把差集写成筛选集。属于单点集 {+0} 恰好表示等于整数零。',
        [],'Vt:(t@'+denom+'<>(t@Z&~t=+0))',()=>p.all('t',()=>{
            const eq=p.use('.=r@',p.refl('t'),p.ax('d\\','Z','t','{+0}'));
            const diff=p.use('.<>t',eq,p.ax('d{@|}','t','Z','~t@{+0}'));
            return p.use('.<>t',diff,p.use('.<>r&',p.ax('.<>i','t@Z'),p.use('.<>rn',p.ax('d{.}','t','+0'))));
        }));
    p.lemma('bDenMul','分母相乘仍可作分母','先分开看两个因子的类型和非零条件，再用整数没有零因子这一结论。',
        ['$a@'+denom,'$b@'+denom],'$a*$b@'+denom,(one,two)=>{
            const [x,nx]=den(p,a,one),[y,ny]=den(p,b,two);
            return makeDen(p,p.use('bZmul',x,y),p.use('bZnz',x,y,nx,ny));
        });
    p.lemma('bZswap','在三个因子中交换后两个','用结合律把要交换的因子放进同一对括号，再交换并还原括号。',
        integers.slice(0,3),'$a*$b*$c=$a*$c*$b',(x,y,z)=>p.trans(
            p.use('bZassoc',x,y,z),times(p.refl(a),p.use('bZcomm',y,z)),p.sym(p.use('bZassoc',x,z,y))));
    p.lemma('bQtest','把分数的成员条件拆开','给任意对象 t。要使 t 落在 a/b 这个等价类里，先要有合法坐标，再要满足交叉相乘的等式。',
        legal.slice(0,2),'($t@Q(($a,$b))<>($t@'+domain+'&$a*Pr2($t)=$b*Pr1($t)))',(x,y)=>{
            const left=pair(a,b);
            const renamed=p.step(':#:vc.{@|}cn,vc.=t',[p.ax('dfQ')],'#t');
            const def=p.mp(p.spec(renamed,left),p.use('.Xi',x,y));
            const fst=p.fst(a,b),snd=p.snd(a,b);
            return p.spec(p.all('#t',()=>{
                const criterion=p.use('.<>t',p.use('.=r@',p.refl('#t'),def),
                    p.ax('d{@|}','#t',domain,'Pr1('+left+')*Pr2(#t)=Pr2('+left+')*Pr1(#t)'));
                const proj=p.use('.=r=',times(fst,p.refl('Pr2(#t)')),times(snd,p.refl('Pr1(#t)')));
                return p.use('.<>t',criterion,p.use('.<>r&',p.ax('.<>i','#t@'+domain),proj));
            }),'$t');
        });
    p.lemma('bQpair','检验一个给定的分数代表','当 t 就是合法的 (c,d) 时，两个投影分别化成 c、d。于是只需检验 ad=bc。',
        legal,'(('+c+','+d+')@Q(($a,$b))<>'+cross+')',(x,y,z,w)=>{
            const crit=p.step('bQtest',[x,y],pair(c,d));
            const proj=p.use('.=r=',times(p.refl(a),p.snd(c,d)),times(p.refl(b),p.fst(c,d)));
            return p.iff(p.assume(pair(c,d)+'@Q(($a,$b))',h=>p.to(proj,p.right(p.to(crit,h)))),
                p.assume(cross,h=>p.back(crit,p.and(p.use('.Xi',z,w),p.back(proj,h)))));
        });
    p.lemma('bQpass','交叉相乘的关系可以传递','已知 ad=bc 和 af=be。把 cf 与 de 都乘 b，用这两条等式把它们化为 adf 与 afd，最后消去 b。',
        [...integers,'~$b=+0','$e@Z','$f@Z',cross,'$a*$f=$b*$e'],'$c*$f=$d*$e',(x,y,z,w,ny,e,f,h,k)=>{
            const left=p.use('bZmul',z,f),right=p.use('bZmul',w,e);
            const eq=p.trans(p.use('bZcomm',left,y),p.sym(p.use('bZassoc',y,z,f)),
                times(p.sym(h),p.refl('$f')),p.use('bZswap',x,w,f),times(k,p.refl(d)),
                p.use('bZassoc',y,e,w),times(p.refl(b),p.use('bZcomm',e,w)),p.use('bZcomm',y,right));
            return p.use('bZcancel',left,right,y,ny,eq);
        });
    p.lemma('bQmove','把同一个成员移到另一类','从 t 取两个整数坐标，交叉等式的传递性保证 t 也属于 c/d 这一类。这里没有假定两个类相等。',
        [...legal,cross,'$t@Q(($a,$b))'],'$t@Q(($c,$d))',(x,y,z,w,h,t)=>{
            const [inside,eq]=p.split(p.to(p.step('bQtest',[x,y],'$t'),t),2);
            const [e,f]=p.split(p.right(p.to(p.ax('.X','$t','Z',denom),inside)),2);
            const [by,ny]=den(p,b,y),[dw]=den(p,d,w),[sf]=den(p,'Pr2($t)',f);
            const result=p.use('bQpass',x,by,z,dw,ny,e,sf,h,eq);
            return p.back(p.step('bQtest',[z,w],'$t'),p.and(inside,result));
        });
    p.lemma('bQeq','两分数相等的充要条件','若两类相等，就把 (c,d) 放进第一类。反过来，分别证明任意 t 属于一类便属于另一类，再用外延公理。',
        legal,'('+equal+'<>'+cross+')',(x,y,z,w)=>{
            const [by]=den(p,b,y),[dw]=den(p,d,w);
            const member=p.back(p.use('bQpair',z,w,z,w),p.use('bZcomm',z,dw));
            const forward=p.assume(equal,h=>p.to(p.use('bQpair',x,y,z,w),p.back(p.use('.=r@',p.refl(pair(c,d)),h),member)));
            const reverse=p.assume(cross,h=>{
                const back=p.trans(p.use('bZcomm',z,by),p.sym(h),p.use('bZcomm',x,dw));
                const all=p.all('#t',()=>p.iff(
                    p.assume('#t@Q(($a,$b))',t=>p.use('bQmove',x,y,z,w,h,t)),
                    p.assume('#t@Q(($c,$d))',t=>p.use('bQmove',z,w,x,y,back,t))));
                return p.call('.ext',['#t',q(a,b),q(c,d)],all);
            });
            return p.iff(forward,reverse);
        });
}
export function den(p,t,fact){return p.split(p.to(p.spec(p.ax('bDen'),t),fact),2);}
export function makeDen(p,integer,nz){return p.back(p.spec(p.ax('bDen'),term(integer)),p.and(integer,nz));}

export function expansion(p){
    return p.finish('同时乘同一个非零整数','原分母 y 和乘数 z 都非零，所以 yz 是合法分母。等式 x(yz)=y(xz) 来自整数乘法的结合律和交换律。',(x,y,z,nz,ny)=>{
        const dy=makeDen(p,y,ny),dz=makeDen(p,z,nz);
        const eq=p.use('bQeq',x,dy,p.use('bZmul',x,z),p.use('bDenMul',dy,dz));
        return p.back(eq,p.trans(p.sym(p.use('bZassoc',x,y,z)),p.use('.=r*',p.use('bZcomm',x,y),p.refl('$z')),p.use('bZassoc',y,x,z)));
    });
}

export function compatible(p){
    const times=(x,y)=>p.use('.=r*',x,y);
    p.lemma('bZfour','把四个因子按列配对','先去掉右边的括号，交换居中的两个因子，再把最后两个因子合在一起。',
        integers,'($a*$b)*($c*$d)=($a*$c)*($b*$d)',(x,y,z,w)=>p.trans(
            p.sym(p.use('bZassoc',p.use('bZmul',x,y),z,w)),
            times(p.use('bZswap',x,y,z),p.refl(d)),
            p.use('bZassoc',p.use('bZmul',x,z),y,w)));
    const add=p.q.sourceLine===2791;
    return p.finish(add?'通分后比较两个新分子':'把两条交叉等式相乘',add?
        '先按乘法分配律分成两项。第一项用 x 的交叉等式，第二项用 y 的交叉等式，剩下的两个分母交换次序即可。':
        '把两条等式的左边相乘，右边也相乘。重新配对，就得到两个积相等所需的交叉等式。',(x,bx,xx,dx,y,fy,yy,hy,xe,ye)=>{
            const hx=p.to(p.use('bQeq',x,bx,xx,dx),xe),hyEq=p.to(p.use('bQeq',y,fy,yy,hy),ye);
            const [b]=den(p,'x2a',bx),[d]=den(p,'x2b',dx),[f]=den(p,'y2a',fy),[h]=den(p,'y2b',hy);
            const mul=(a,b)=>p.use('bZmul',a,b);
            const left=p.use('bDenMul',bx,fy),right=p.use('bDenMul',dx,hy);
            const part=(a,b,c,d,first,second,i,j,k,l)=>p.trans(p.use('bZfour',a,b,c,d),
                times(first,second),p.use('bZfour',i,j,k,l));
            if(!add)return p.back(p.use('bQeq',mul(x,y),left,mul(xx,yy),right),
                part(x,y,d,h,hx,hyEq,b,xx,f,yy));
            const plus=(a,b)=>p.use('bZadd',a,b);
            const af=mul(x,f),be=mul(b,y),ch=mul(xx,h),dg=mul(d,yy),bf=mul(b,f),dh=mul(d,h);
            const reverse=(one,two,three)=>p.trans(p.use('bZcomm',plus(one,two),three),
                p.use('bZdist',three,one,two),p.use('.=r+',p.use('bZcomm',three,one),p.use('bZcomm',three,two)));
            const first=part(x,f,d,h,hx,p.refl('y2a*y2b'),b,xx,f,h);
            const second=part(b,y,d,h,p.refl('x2a*x2b'),hyEq,b,d,f,yy);
            const eq=p.trans(reverse(af,be,dh),p.use('.=r+',first,second),p.sym(p.use('bZdist',bf,ch,dg)));
            return p.back(p.use('bQeq',plus(af,be),left,plus(ch,dg),right),eq);
        });
}
