import {denom,den} from '../rationals/fractions.mjs';
import {representatives} from '../rationals/operations.mjs';
import {ring} from '../rationals/ring.mjs';

const rep=(top,base,value)=>`(${top}@Z&(${base}@${denom}&~${base}<=+0)&Q((${top},${base}))=${value})`;
const pair=['$x@Q','$y@Q'];
const mesh='Q((+1,Z((n+1,0))))';
const grid=index=>`(0q+Q((Z((${index},0)),Z((n+1,0)))))`;
const square=point=>`(${point}*${point})`;

const inverse='Er:(r@Q&0q<=r&#nf($x,r)*r=1q)';

export function rootInverses(p){
    if(p.fs.deductions.bRootUndo)return;
    ring(p);
    p.lemma('bRootFlip','为正分数找非负倒数',
        '取 x=a/b，分母 b 为正。由 x>0 得 a 也为正，故 b/a 是非负有理数。交叉相乘可验两数之积为一。',
        [rep('$a','$b','#nf($x,r)'),'~#nf($x,r)<=0q'],inverse,(entry,positive)=>{
            const [top,sign,value]=p.split(entry,3),valid=p.left(sign);
            const [base]=den(p,'$b',valid);
            const strict=p.to(p.use('.<>rn',p.right(p.use('bOrdSigns',entry))),positive);
            const bottom=p.use('bOrdNZ',top,strict),legal=p.left(bottom);
            const fact=p.use('bQin',base,legal);
            const signs=p.use('bOrdSigns',p.and(base,bottom,p.refl('Q(($b,$a))')));
            const lower=p.back(p.left(signs),p.use('bOrdNonneg',base,p.right(sign)));
            const test=p.use('bQeq',p.use('bZmul',top,base),p.use('bDenMul',valid,legal),p.ax('.+1@Z'),p.ax('bDenOne'));
            const product=p.rw(value,p.use('bQpairMul',top,valid,base,legal),1);
            const equal=p.back(test,p.use('.=r*',p.use('bZcomm',top,base),p.refl('+1')));
            return p.exists('r','r@Q&0q<=r&#nf($x,r)*r=1q','Q(($b,$a))',p.and(fact,lower,p.trans(product,equal,p.sym(p.ax('dQ1')))));
        });
    p.lemma('bRootInverse','把分母调成正数',
        '任取 x 的代表 u/v，先换成 uv/v²。这样就能用上一表，所得结论只涉及 x。',
        ['#nf($x,r)@Q','~#nf($x,r)<=0q'],inverse,(rat,positive)=>representatives(p,[rat],entry=>{
            const norm=p.use('bOrdSquare',entry.num,entry.valid);
            return p.use('bRootFlip',p.and(p.left(norm),p.trans(p.right(norm),entry.eq)),positive);
        }));
    p.lemma('bRootUndo','消去一对互逆因子',
        '把末尾的 y 和 z 括起来，代入 yz=1，再用 x·1=x。',
        [...pair,'$z@Q','$y*$z=1q'],'($x*$y)*$z=$x',(first,second,third,unit)=>
            p.trans(p.use('bQmulAssoc',first,second,third),p.use('.=r*',p.refl('$x'),unit),p.use('bQmulOne',first)));
}

export function rootSquares(p){
    if(p.fs.deductions.bRootBetween)return;
    rootInverses(p);
    const zero=()=>p.ax('bQzero'),one=()=>p.ax('bQone');
    const add=(left,right)=>p.use('bQadd',left,right);
    const mul=(left,right)=>p.use('bQmul',left,right);
    const comm=(left,right)=>p.use('bQmulComm',left,right);
    const le=(...facts)=>p.use('bQtrans',...facts);
    const same=rat=>p.use('.|i',p.use('bQtotal',rat,rat));
    const shift=(first,second,term,order)=>p.to(p.use('bQaddShift',first,second,term),order);
    const plus=(first,second,third,fourth,left,right)=>{
        const start=shift(second,fourth,first,right);
        const end=p.to(p.use('bZleCong',p.use('bQaddComm',fourth,first),p.use('bQaddComm',fourth,third)),
            shift(first,third,fourth,left));
        return le(add(first,second),add(first,fourth),add(third,fourth),start,end);
    };
    const nonneg=(left,right,first,second)=>p.rw(p.use('bQzeroMul',zero()),
        p.use('bQmono',zero(),zero(),left,right,same(zero()),same(zero()),first,second),1);
    p.lemma('bRootStrict','非负有理数平方后仍严格有序',
        '设 0≤x<y。若 y²≤x²，则 y²≤x²≤xy。两边同乘 y 的非负倒数就得到 y≤x。',
        ['$x@Q','#nf($y,r)@Q','0q<=$x','~#nf($y,r)<=$x'],'~#nf($y,r)*#nf($y,r)<=$x*$x',(first,second,lower,strict)=>{
            const order=p.either(p.use('bQtotal',first,second),yes=>yes,no=>p.step('.m',[no,strict],'$x<=#nf($y,r)'));
            const sign=le(zero(),first,second,lower,order);
            const pos=p.contra('#nf($y,r)<=0q',back=>[le(second,zero(),first,back,lower),strict]);
            const upper=p.use('bQmono',first,first,first,second,lower,lower,same(first),order);
            return p.take(p.use('bRootInverse',second,pos),'#inv',data=>{
                const [rat,nn,unit]=p.split(data,3);
                const undo=point=>p.use('bRootUndo',point,second,rat,unit);
                return p.contra('#nf($y,r)*#nf($y,r)<=$x*$x',back=>{
                    const mid=le(mul(second,second),mul(first,first),mul(first,second),back,upper);
                    const scaled=p.use('bQmono',mul(second,second),rat,mul(first,second),rat,
                        nonneg(second,second,sign,sign),nn,mid,same(rat));
                    return [p.to(p.use('bZleCong',undo(second),undo(first)),scaled),strict];
                });
            });
        });
    p.lemma('bRootUnit','加一严格增大',
        '如果 x+1≤x，把右边改写成 x+0，消去 x 就会得到 1≤0。',
        ['$x@Q'],'~$x+1q<=$x',point=>p.contra('$x+1q<=$x',back=>{
            const identity=p.trans(p.use('bQaddComm',point,zero()),p.use('bQzeroAdd',point));
            const reverse=p.back(p.use('bQaddShift',one(),zero(),point),p.rw(p.sym(identity),back,-1));
            const pos=p.ax('bQonePos');
            return [p.use('bQanti',one(),zero(),reverse,p.left(pos)),p.right(pos)];
        }));
    p.lemma('bRootBound','给平方不超过 a 的点取统一上界',
        '设 a≥0。若 x≤1，就有 x≤1≤a+1。若 1≤x，就有 x=x·1≤x²≤a。',
        [...pair,'0q<=$y','$x*$x<=$y'],'$x<=$y+1q',(point,limit,nn,bound)=>{
            const up=p.use('bQupOne',limit),end=p.left(up);
            return p.either(p.use('bQtotal',point,one()),small=>{
                const order=plus(zero(),one(),limit,one(),nn,same(one()));
                return le(point,one(),end,small,p.rw(p.use('bQzeroAdd',one()),order,1));
            },large=>{
                const pos=p.left(p.ax('bQonePos'));
                const order=p.use('bQmono',point,one(),point,point,le(zero(),one(),point,pos,large),pos,same(point),large);
                const below=le(point,mul(point,point),limit,p.rw(p.use('bQmulOne',point),order,1),bound);
                return le(point,limit,end,below,p.right(up));
            });
        });
    p.lemma('bRootExpand','算出一步的平方增量',
        '从 x 走到 x+h，平方增加 xh+h(x+h)。提出 h，剩下的因子是两个端点的和。',
        pair,'($x+$y)*($x+$y)=$x*$x+$y*($x+($x+$y))',(point,step)=>{
            const end=add(point,step),dist=(first,second,third)=>p.use('bQdist',first,second,third);
            const rewrite=(left,right)=>p.use('.=r+',left,right);
            const first=p.trans(comm(end,point),dist(point,point,step),rewrite(p.refl('$x*$x'),comm(point,step)));
            return p.trans(dist(end,point,step),rewrite(first,comm(end,step)),
                p.use('bQaddAssoc',mul(point,point),mul(step,point),mul(step,end)),
                rewrite(p.refl('$x*$x'),p.sym(dist(step,point,end))));
        });
    const small=`En:(n@N&${mesh}*c<=e)`;
    p.lemma('bRootMesh','让步长乘以 c 不超过误差 e',
        '取 c 的非负倒数 r。由 (er)c=e>0 可知 er 非零，故有自然数 n 使 1/(n+1)≤er。再乘回 c。',
        ['c@Q','~c<=0q','e@Q','0q<=e','~e=0q'],small,(factor,pos,error,nn,nz)=>{
            const sign=p.either(p.use('bQtotal',zero(),factor),yes=>yes,no=>p.step('.m',[no,pos],'0q<=c'));
            return p.take(p.use('bRootInverse',factor,pos),'r',data=>{
                const [rat,lower,unit]=p.split(data,3);
                const scaled=mul(error,rat),ge=nonneg(error,rat,nn,lower);
                const undo=p.use('bRootUndo',error,rat,factor,p.trans(comm(rat,factor),unit));
                const ne=p.contra('e*r=0q',eq=>[p.trans(p.sym(undo),p.use('.=r*',eq,p.refl('c')),p.use('bQzeroMul',factor)),nz]);
                return p.take(p.use('bQarch',scaled,ge,ne),'n',data=>{
                    const index=p.left(data),size=p.left(p.use('bQrecip',index));
                    const order=p.use('bQmono',p.left(size),factor,scaled,factor,p.right(size),sign,p.right(data),same(factor));
                    return p.step('.Ei',[p.and(index,p.rw(undo,order,-1))],'n');
                });
            });
        });
    const cap='((a+1q)+((a+1q)+1q))';
    const interval=['a@Q','b@Q','0q<=a','~b<=a'];
    const fine=`${mesh}*${cap}<=b-a`;
    p.lemma('bRootFine','按区间宽度选择网格',
        '记 B=a+1。只要 x²≤a，就有 x≤B。步长 h 至多为一，所以两个端点的和至多为 B+(B+1)。用这个正数作 c，取 e=b−a。',
        interval,`En:(n@N&${fine})`,(first,second,nn,strict)=>{
            const up=p.use('bQupOne',first),bound=p.left(up),end=p.left(p.use('bQupOne',bound));
            const lower=le(zero(),first,bound,nn,p.right(up));
            const order=plus(zero(),end,bound,end,lower,same(end));
            const below=p.rw(p.use('bQzeroAdd',end),order,1),factor=add(bound,end);
            const pos=p.contra(`${cap}<=0q`,no=>[
                le(end,zero(),bound,le(end,factor,zero(),below,no),lower),p.use('bRootUnit',bound)]);
            const rule=p.ax('vv>>>>>bRootMesh','c','e');
            return p.mp(p.spec(rule,cap,'b-a'),factor,pos,...p.split(p.use('bQgap',first,second,strict),3));
        });
    const setup=['a@Q','b@Q','0q<=a','n@N',fine];
    const below=point=>`(0q<=${point}&${square(point)}<=a)`;
    const target='Et:(t@Q&0q<=t&~t*t<=a&t*t<=b)';
    p.lemma('bRootStep','跨过 a 的一步不会越过 b',
        '由 x²≤a 得 x≤B。把 x≤B 和 x+h≤B+1 相加，再乘非负步长 h。这样平方增量至多为 b−a。',
        [...setup,'u@Q',below('u')],`0q<=u+${mesh}&${square(`(u+${mesh})`)}<=b`,
        (first,second,nn,index,size,point,start)=>{
            const [step,ge,small]=p.split(p.use('bQrecip',index),3),end=add(point,step);
            const lower=(left,right,ln,rn)=>p.rw(p.use('bQzeroAdd',zero()),plus(zero(),zero(),left,right,ln,rn),1);
            const sign=lower(point,step,p.left(start),ge);
            const bound=add(first,one()),limit=add(bound,one());
            const order=p.use('bRootBound',point,first,nn,p.right(start));
            const sum=add(point,end),top=add(bound,limit);
            const total=plus(point,end,bound,limit,order,plus(point,step,bound,one(),order,small));
            const scale=p.use('bQmono',step,sum,step,top,ge,lower(point,end,p.left(start),sign),same(step),total);
            const gap=le(mul(step,sum),mul(step,top),p.use('bQsub',second,first),scale,size);
            const upper=p.use('bQshiftLe',mul(point,point),first,second,mul(step,sum),p.right(start),gap);
            return p.and(sign,p.rw(p.sym(p.use('bRootExpand',point,step)),upper,1));
        });
    const at=(index,pos)=>p.use('bQgrid',zero(),index,pos);
    const state=pos=>below(grid(pos));
    p.lemma('bRootInduct','若找不到平方，所有网格点的平方都不超过 a',
        '从零开始归纳。若前一点的平方不超过 a，下一点的平方就不超过 b。它一旦大于 a，就能用这个点见证所求的存在式。',
        [...setup,`~(${target})`],`Vx:(x@N>${state('x')})`,(first,second,nn,index,size,none)=>{
            const origin=p.use('bQgridZero',zero(),index);
            const init=p.trans(p.use('.=r*',origin,origin),p.use('bQzeroMul',zero()));
            const base=p.and(p.rw(p.sym(origin),same(zero()),-1),p.rw(p.sym(init),nn,1));
            const local=p.all('u',()=>p.use('>>bRootStep',first,second,nn,index,size));
            const step=p.all('x',()=>p.assume('x@N',pos=>p.assume(state('x'),start=>{
                const here=p.mp(p.spec(local,grid('x')),at(index,pos),start);
                const next=p.rw(p.sym(p.use('bQgridStep',zero(),index,pos)),here);
                const rat=at(index,p.mp(p.spec(p.ax('apn2'),'x'),pos));
                const upper=p.absurd(`${square(grid('S(x)'))}<=a`,no=>[
                    p.exists('t','t@Q&0q<=t&~t*t<=a&t*t<=b',grid('S(x)'),p.and(rat,p.left(next),no,p.right(next))),none]);
                return p.and(p.left(next),upper);
            })));
            return p.call('apn5',[state('w'),'w'],base,step);
        });
    p.lemma('bRootCross','网格总能走到 B+1',
        '取一个不低于 B+1 的网格点。若还没有找到所求的平方，归纳结论就会迫使这个点不超过 B。',
        setup,target,(first,second,nn,index,size)=>p.absurd(target,none=>{
            const all=p.use('bRootInduct',first,second,nn,index,size,none);
            const bound=add(first,one()),end=add(bound,one());
            const far=p.use('bQgridFar',zero(),index,end);
            const back=p.take(far,'k',fact=>{
                const pos=p.left(fact),point=at(index,pos);
                const upper=p.use('bRootBound',point,first,nn,p.right(p.mp(p.spec(all,'k'),pos)));
                return le(end,point,bound,p.right(fact),upper);
            });
            return [back,p.use('bRootUnit',bound)];
        }));
    p.lemma('bRootBetween','在 (a,b] 内找一个有理数的平方',
        '已知 0≤a<b。取前面选出的步长，在这张网格上找 t≥0，使 a<t²≤b。允许 t²=b，稍后会把 b 选在分割内部。',
        interval,target,(first,second,nn,strict)=>p.take(p.use('bRootFine',first,second,nn,strict),'n',data=>
            p.use('bRootCross',first,second,nn,p.left(data),p.right(data))));
}
