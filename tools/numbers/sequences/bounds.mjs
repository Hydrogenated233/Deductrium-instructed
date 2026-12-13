import {domain,denom,den} from '../rationals/fractions.mjs';
const integer=n=>'Z(('+n+',0))',base=n=>integer(n+'+1');
const rational=(a,b)=>'Q(('+a+','+b+'))',mesh=n=>rational('+1',base(n));
const rep='$a@Z&($b@'+denom+'&~$b<=+0)&Q(($a,$b))=$x';
const zeroN=p=>p.ax('apn1');
export function bounds(p){
    const zero=()=>zeroN(p),unit=()=>p.ax('.1@N'),z=()=>p.ax('.+0@Z'),one=()=>p.ax('.+1@Z');
    const add=(a,b)=>p.use('<<.+@N',a,b),I=n=>p.use('.@Z',n,zero());
    const Zle=(a,b)=>p.use('bZleCong',a,b),move=(l,r,h)=>p.to(Zle(l,r),h);
    const pairLe=(a,b,c,d)=>p.use('bZpairLe',a,b,c,d);
    const nonnegative=(a,h)=>p.use('bOrdNonneg',a,h);
    const id=t=>p.refl(t);
    const add0=a=>p.use('<d+1',a),zeroAdd=a=>p.use('<.0+',a);
    const plus=(x,y)=>p.use('.=r+',x,y),shift=(a,b,c)=>p.use('bZshift',a,b,c);
    const leSum=(x,y)=>p.use('<<.<=+',x,y);
    const compare=(x,y)=>p.use('bOrdCompare',x,y);
    const mul=(x,y)=>p.use('bZmul',x,y);
    const byOne=x=>p.trans(p.use('bZcomm',x,one()),p.use('bZoneMul',x));
    const toRight=(x,y,h)=>p.to(Zle(x,y),h);
    const numerator=n=>p.use('bBoundNN',n);
    const names=(letter,set,fact,fn)=>{
        const t='#u',isInt=set==='Z',source=isInt?'NXN':domain;
        const image=p.trans(p.ax('d'+set),p.ax('.{|@}cn','x',t,source,set+'(x)'));
        const member=p.to(p.use('.=r@',id(letter),image),fact);
        const raw=p.to(p.ax('d{|@}',letter,t,source,set+'('+t+')'),member);
        return p.take(raw,t,entry=>{
            if(!isInt)return fn(p.use('bOrdRep',entry));
            const data=p.to(p.ax('.X',t,'N','N'),p.left(entry));
            const eq=p.trans(p.sym(p.right(entry)),p.rw(p.left(data),id('Z('+t+')'),-1));
            return fn(...p.split(p.right(data),2),eq);
        });
    };
    p.lemma('bBoundPlus','自然数加一就是后继','将 1 展开为 S(0)，用加法的递推式和 n+0=n。',
        ['$n@N'],'$n+1=S($n)',n=>p.trans(plus(id('$n'),p.ax('d1')),p.use('<<d+2',n,zero()),p.rw(add0(n),id('S($n+0)'),-1)));
    p.lemma('bBoundNN','自然数嵌入整数后非负','比较 (0,0) 和 (n,0)。两个交叉和分别是零和 n。',
        ['$n@N'],'+0<='+integer('$n'),n=>{
            const order=leSum(zero(),n);
            const ints=p.back(pairLe(zero(),zero(),n,zero()),move(p.sym(add0(zero())),id('0+$n'),order));
            return p.rw(p.sym(p.ax('dZ0')),ints,1);
        });
    p.lemma('bBoundLe','嵌入整数保持自然数次序','用第二坐标为零的两对数比较，消去交叉和中的零。',
        ['$n@N','$m@N','$n<=$m'],integer('$n')+'<='+integer('$m'),(n,m,h)=>
            p.back(pairLe(n,zero(),m,zero()),p.back(Zle(add0(n),zeroAdd(m)),h)));
    p.lemma('bBoundDen','正的网格分母','n+1 至少等于一。写成整数后仍至少等于一，所以它大于零，可以作分母。',
        ['$n@N'],base('$n')+'@'+denom+'&~'+base('$n')+'<=+0',n=>{
            const ge=p.use('bBoundLe',unit(),add(n,unit()),move(id('1'),p.use('<<.+s',unit(),n),leSum(unit(),n)));
            const strict=p.contra(base('$n')+'<=+0',back=>[
                p.use('bZtrans',one(),I(add(n,unit())),z(),p.rw(p.sym(p.ax('dZ1')),ge,1),back),p.right(p.ax('bOrdUnit'))]);
            return p.use('bOrdNZ',I(add(n,unit())),strict);
        });
    const next=n=>add(n,unit());
    const meshRep=(t,n)=>p.and(one(),p.use('bBoundDen',n),id(mesh(t)));
    p.lemma('bQrecipAnti','正的单位分数随分母增大而减小','两个分子都是一。交叉相乘后，所需的比较恰好是 i+1≤j+1。',
        ['$i@N','$j@N','$i<=$j'],mesh('$j')+'<='+mesh('$i'),(i,j,le)=>{
            const h=p.use('bBoundLe',next(i),next(j),p.to(shift(i,j,unit()),le));
            const order=p.back(Zle(p.use('bZoneMul',I(next(i))),p.use('bZoneMul',I(next(j)))),h);
            return p.back(compare(meshRep('$j',j),meshRep('$i',i)),order);
        });
    p.lemma('bQrecip','单位分数介于零与一之间','分子和分母都为正。将分母与 1 比较，就得到所有项的共同上界 1q。',
        ['$n@N'],mesh('$n')+'@Q&0q<='+mesh('$n')+'&'+mesh('$n')+'<=1q',n=>{
            const data=meshRep('$n',n),q=p.use('bQin',one(),p.left(p.use('bBoundDen',n)));
            const pos=p.back(p.left(p.use('bOrdSigns',data)),nonnegative(one(),p.right(p.ax('bOrdUnit'))));
            const d=next(n);
            const ge=p.use('bBoundLe',unit(),d,move(id('1'),p.use('<<.+s',unit(),n),leSum(unit(),n)));
            const upper=p.back(Zle(p.use('bZoneMul',one()),p.use('bZoneMul',I(d))),p.rw(p.sym(p.ax('dZ1')),ge,1));
            const max=p.back(compare(data,p.and(one(),p.ax('bOrdUnit'),p.sym(p.ax('dQ1')))),upper);
            return p.and(q,pos,max);
        });
    p.lemma('bBoundGap','自然数严格增大至少差一','由 v≤u 取出差 k。若 k=0 就有 u=v。否则 k 是后继 S(j)，即 v+1 之后还可以再加 j 得到 u。',
        ['$u@N','$v@N','~$u<=$v'],'1+$v<=$u',(u,v,lt)=>{
            const le=p.mp(p.to(p.ax('d|','$u<=$v','$v<=$u'),p.use('<<.<=|>=',u,v)),lt);
            const local=p.step(':#:vvcc.Ecn<>,vvcc.<>t',[p.ax('d<=')],'#k');
            const def=p.step('v.Vcn',[local],'#n');
            const gap=p.to(p.mp(p.spec(def,'$v','$u'),v,u),le);
            return p.take(gap,'#k',entry=>{
                const [k,eq]=p.split(entry,2);
                const nz=p.contra('#k=0',isZero=>{
                    const equal=p.trans(p.sym(eq),plus(id('$v'),isZero),add0(v));
                    return [move(p.sym(equal),id('$v'),p.use('<.<=i',v)),lt];
                });
                const pred=p.step('vcc.Ecn',[p.ax('.pred')],'#j');
                return p.take(p.mp(p.spec(pred,'#k'),k,nz),'#j',h=>{
                    const j=p.right(h);
                    const successor=p.trans(p.use('<<.+s',unit(),j),p.use('bBoundPlus',j),p.sym(p.left(h)));
                    const order=move(id('1'),successor,leSum(unit(),j));
                    const added=p.to(shift(unit(),k,v),order);
                    return move(id('1+$v'),p.trans(p.use('<<.+s',k,v),eq),added);
                });
            });
        });
    p.lemma('bBoundPositive','正整数至少为一','把整数写成 u−v。它严格为正说明 u 不小于等于 v，将所得 1+v≤u 译回整数次序。',
        ['$x@Z','~$x<=+0'],'+1<=$x',(x,h)=>names('$x','Z',x,(u,v,eq)=>{
            const le=p.use('.<>t',Zle(eq,p.ax('dZ0')),pairLe(u,v,zero(),zero()));
            const lt=p.to(p.use('.<>rn',p.use('.<>t',le,Zle(add0(u),add0(v)))),h);
            const order=p.use('bBoundGap',u,v,lt);
            const required=p.back(pairLe(unit(),zero(),u,v),p.rw(p.sym(zeroAdd(u)),order,-1));
            return move(p.sym(p.ax('dZ1')),p.sym(eq),required);
        }));
    const fresh='#nf($x,k)';
    p.lemma('bBoundInteger','为任意整数取自然数上界','若 x 用 (u,v) 表示，则 x≤u。用第一坐标作所需的自然数。',
        [fresh+'@Z'],'Ek:(k@N&'+fresh+'<='+integer('k')+')',x=>names(fresh,'Z',x,(u,v,eq)=>{
            const le=move(p.sym(add0(u)),p.use('<<.+s',u,v),leSum(u,v));
            const h=p.back(pairLe(u,v,u,zero()),le);
            return p.exists('k','k@N&'+fresh+'<='+integer('k'),'Pr1(#u)',p.and(u,p.rw(p.sym(eq),h,1)));
        }));
    p.lemma('bBoundScale','乘一个至少为一的整数','给 1≤a 两边同乘非负的 b，得到 b≤ab。可将先前得到的上界继续放大。',
        ['$a@Z','$b@Z','~$a<=+0','+0<=$b'],'$b<=$a*$b',(a,b,h,k)=>{
            const prod=p.use('bZscale',one(),a,b,p.use('bBoundPositive',a,h),k);
            return p.rw(p.use('bZoneMul',b),prod,1);
        });
    p.lemma('bBoundCompare','给正分母分数找自然数上界','若 a≤n，因 b≥1，便有 a≤nb。比较 a/b 与 n/1，只需这条不等式。',
        [rep,'$n@N','$a<='+integer('$n')],'$x<='+rational(integer('$n'),'+1'),(data,n,le)=>{
            const [a,d]=p.split(data,3),[b]=den(p,'$b',p.left(d)),whole=I(n);
            const scale=p.use('bBoundScale',b,whole,p.right(d),numerator(n));
            const h=p.use('bZtrans',a,whole,mul(b,whole),le,scale);
            const cr=p.back(Zle(byOne(a),p.use('bZcomm',whole,b)),h);
            return p.back(compare(data,p.and(whole,p.ax('bOrdUnit'),id(rational(integer('$n'),'+1')))),cr);
        });
    p.lemma('bQboundNat','自然数在有理数中没有上界','取正分母代表，先给分子找一个自然数上界。这个自然数也能挡住整个分数。',
        [fresh+'@Q'],'Ek:(k@N&'+fresh+'<='+rational(integer('k'),'+1')+')',x=>names(fresh,'Q',x,data=>{
            const a=p.left(p.left(data));
            return p.take(p.use('bBoundInteger',a),'#n',entry=>
                p.exists('k','k@N&'+fresh+'<='+rational(integer('k'),'+1'),'#n',
                    p.and(p.left(entry),p.use('bBoundCompare',data,p.left(entry),p.right(entry)))));
        }));
    p.lemma('bBoundFit','让一个单位分数落在指定误差以内','设 e=a/b>0。正整数 a 至少是一。只要 n≥b，就有 b≤a(n+1)，即 1/(n+1)≤e。',
        [rep,'~$x<=0q','$n@N','$b<='+integer('$n')],mesh('$n')+'<=$x',(data,pos,n,le)=>{
            const [a,d]=p.split(data,3),[b]=den(p,'$b',p.left(d));
            const sign=p.to(p.use('.<>rn',p.right(p.use('bOrdSigns',data))),pos);
            const step=next(n),sz=I(step),bound=p.use('bBoundLe',n,step,leSum(n,unit()));
            const lower=p.use('bZtrans',b,I(n),sz,le,bound);
            const upper=p.use('bBoundScale',a,sz,sign,numerator(step));
            const eq=p.use('bZtrans',b,sz,mul(a,sz),lower,upper);
            return p.back(compare(meshRep('$n',n),data),p.rw(p.sym(p.use('bZoneMul',b)),eq,1));
        });
    const ep='#nf($x,k)';
    p.lemma('bQarch','给定正误差，找出足够小的步长','先用反对称性排除 e≤0q。把 e 写成正分母分数，给分母取一个自然数上界 k，便可使用上表。',
        [ep+'@Q','0q<='+ep,'~'+ep+'=0q'],'Ek:(k@N&'+mesh('k')+'<='+ep+')',(x,h,nz)=>{
            const strict=p.contra(ep+'<=0q',back=>[p.use('bQanti',x,p.ax('bQzero'),back,h),nz]);
            return names(ep,'Q',x,data=>{
                const b=p.left(p.to(p.spec(p.ax('bDen'),p.left(p.right(p.left(data))).ast.nodes[0]),p.left(p.right(p.left(data)))));
                return p.take(p.use('bBoundInteger',b),'#n',entry=>p.exists('k','k@N&'+mesh('k')+'<='+ep,'#n',
                    p.and(p.left(entry),p.use('bBoundFit',data,strict,p.left(entry),p.right(entry)))));
            });
        });
    p.lemma('bQupOne','往右移动一个单位','把 0≤1 两边都加 a，再化简 a+0。',['$a@Q'],'($a+1q)@Q&$a<=$a+1q',a=>{
        const zeroQ=p.ax('bQzero'),oneQ=p.ax('bQone');
        const le=p.to(p.use('bQaddShift',zeroQ,oneQ,a),p.left(p.ax('bQonePos')));
        const equal=p.trans(p.use('bQaddComm',a,zeroQ),p.use('bQzeroAdd',a));
        return p.and(p.use('bQadd',a,oneQ),p.rw(equal,le,1));
    });
}
