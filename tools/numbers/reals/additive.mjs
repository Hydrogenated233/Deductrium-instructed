// Prerequisites on the same Proof: integers, fractions, integerOrder, operations,
// order, sums, density. For 2819, 2821, 2832 and 2834 also register differences
// (bQsub, bQrestore, bDiffLimit). No sequence or real arithmetic is assumed.
// Each entry builds the local tables it needs. Neither cut construction
// assumes dR+ or dR-. Additional entry points after obtaining the definitions:
//   realAddition / realCommutativity / realAssociativity: dR+
//   realSubtraction: dR-
//   rationalEmbedding: dQ2R; embeddingAddition also needs dR+
//   realZero: dRn; realNonnegative also needs dR<=; realAddZero needs dRn, dR+
//   realNegation: dRn, dR+, dR-, and the rational mesh lemmas from bounds/grid.
// For the primitive dQ2R only the open-ray theorems are unrestricted. Its
// guarded consequences cannot discharge the unrestricted goal of 2832.
const allRule=(p,name,vars,count)=>p.ax('v'.repeat(vars.length)+'>'.repeat(count)+name,...vars);
const inst=(p,name,terms,...facts)=>p.mp(p.spec(p.ax(name),...terms),...facts);
const diff=(p,a,k)=>p.spec(p.ax('bRcomplement'),a,k);
const real=(p,a,r)=>p.to(p.spec(p.ax('bRdefinition'),a),r);
const point=(p,a,k,r,h)=>inst(p,'bRpoint',[a,k],r,h);
const inside=(p,a,k,r,h)=>inst(p,'bRmember',[a,k],r,h);
const local=(a,k)=>`${k}@Q&(Vw:(w@Q>w<=${k}>w@${a}))&(Et:(t@${a}&~t<=${k}))`;

export function criteria(p){
    if(p.fs.deductions.bRtest)return;
    p.lemma('bRcomplement','在有理数中取补集','展开差集的筛选条件。后面遇到外点时，先取出它属于 Q 这一项。',
        [],'Va:Vk:(k@Q\\a<>(k@Q&~k@a))',()=>p.all('a',()=>p.all('k',()=>
            p.use('.<>t',p.use('.=r@',p.refl('k'),p.ax('d\\','Q','k','a')),p.ax('d{@|}','k','Q','~k@a')))));
    const order='Vx:Vy:(x@a>y@Q\\a>(x<=y&~x=y))',max='Ex:(x@a&Vy:(y@a>x>=y))';
    p.lemma('bRdefinition','展开戴德金分割（Dedekind cut）',
        'a 属于 Pow(Q) 就是 a⊆Q。再把分割定义展开，读出非空、真包含、覆盖、严格分离和没有最大元。',
        [],`Va:(a@R<>(a<Q&(~a={}&~a=Q&(Q\\a)Ua=Q&(${order})&~(${max}))))`,()=>p.all('a',()=>
            p.use('.<>t',p.use('.<>t',p.use('.=r@',p.refl('a'),p.ax('dR')),p.ax('d{@|}','a','Pow(Q)','DdkCut(a)')),
                p.use('.<>r&',p.ax('dPow','a','Q'),p.spec(p.ax('ddkCut'),'a')))));
    p.lemma('bRedges','每个分割都有内点和外点','若没有内点，a 就是空集。若没有外点，每个有理数都在 a 中，便有 a=Q。',
        ['a@R'],'(Ek:k@a)&(Ek:k@Q\\a)',r=>{
            const info=real(p,'a',r),edges=p.left(p.left(p.left(p.right(info))));
            const start=p.absurd('Ek:k@a',none=>[
                p.mp(p.spec(p.ax('.={}'),'a'),p.step('.Vcn',[p.use(':.nEVn,<<.<>1',none)],'y')),p.left(edges)]);
            const end=p.absurd('Ek:k@Q\\a',none=>{
                const never=p.use(':.nEVn,<<.<>1',none);
                const all=p.all('k',()=>p.assume('k@Q',q=>p.absurd('k@a',no=>[
                    p.back(diff(p,'a','k'),p.and(q,no)),p.spec(never,'k')])));
                return [p.call('.=<',['a','Q'],p.and(p.left(info),p.back(p.ax('d<','Q','k','a'),all))),p.right(edges)];
            });
            return p.and(start,end);
        });
    p.lemma('bRlocal','内点左边的有理数都在分割内，右边还有内点',
        '若 w≤k 却在外面，严格分离要求 k<w。若找不到大于 k 的内点，k 就是最大元。',
        ['a@R','k@a'],local('a','k'),(r,h)=>{
            const info=real(p,'a',r),clauses=p.right(info);
            const q=p.mp(p.spec(p.to(p.ax('d<','a','k','Q'),p.left(info)),'k'),h);
            const down=p.all('w',()=>p.assume('w@Q',w=>p.assume('w<=k',le=>p.absurd('w@a',no=>{
                const sep=p.mp(p.spec(p.right(p.left(clauses)),'k','w'),h,p.back(diff(p,'a','w'),p.and(w,no)));
                return [p.use('bQanti',q,w,p.left(sep),le),p.right(sep)];
            }))));
            const next=p.absurd('Et:(t@a&~t<=k)',none=>{
                const never=p.use(':.nEVn,<<.<>1',none);
                const all=p.all('y',()=>p.assume('y@a',y=>p.back(p.ax('d>=','k','y'),
                    p.absurd('y<=k',no=>[p.and(y,no),p.spec(never,'y')]))));
                return [p.exists('x','x@a&Vy:(y@a>x>=y)','k',p.and(h,all)),p.right(clauses)];
            });
            return p.and(q,down,next);
        });
    p.lemma('bRpoint','把内点性质用于任意分割','给定分割 a 和内点 k，可分别取出 k 的类型、向下封闭性和更大的内点。',
        [],`Va:Vk:(a@R>k@a>(${local('a','k')}))`,()=>allRule(p,'bRlocal','ak',2));
    p.lemma('bRmember','分割中的元素都是有理数','从内点的三条性质中单独取出第一条，后面可直接代入任意点。',
        [],'Va:Vk:(a@R>k@a>k@Q)',()=>p.all('a',()=>p.all('k',()=>p.assume('a@R',r=>
            p.assume('k@a',h=>p.left(p.left(p.use('bRlocal',r,h))))))));
    p.lemma('bRcheck','用向下封闭和右侧内点检验分割',
        '若外点 y≤内点 x，向下封闭会把 y 收进来。再对每个候选最大元 x 取一个更大的内点 t，就排除了最大元。',
        ['~a={}','~a=Q',`Vk:(k@a>(${local('a','k')}))`],'a@R',(nonempty,proper,each)=>{
            const at=(k,h)=>p.mp(p.spec(each,k),h);
            const all=p.all('k',()=>p.assume('k@a',h=>p.left(p.left(at('k',h)))));
            const sub=p.back(p.ax('d<','a','k','Q'),all);
            const cover=p.all('k',()=>{
                const def=p.ax('dU','k','Q\\a','a'),comp=diff(p,'a','k');
                return p.iff(p.assume('k@((Q\\a)Ua)',h=>p.either(p.to(def,h),o=>p.left(p.to(comp,o)),i=>p.mp(p.spec(all,'k'),i))),
                    p.assume('k@Q',q=>p.back(def,p.cases('k@a',i=>p.step('.|2',[i],'k@Q\\a'),
                        no=>p.step('.|1',[p.back(comp,p.and(q,no))],'k@a')))));
            });
            const sep=p.all('x',()=>p.all('y',()=>p.assume('x@a',h=>p.assume('y@Q\\a',out=>{
                const [q,down]=p.split(p.left(at('x',h)),2),[y,no]=p.split(p.to(diff(p,'a','y'),out),2);
                const lt=p.contra('y<=x',le=>[p.mp(p.spec(down,'y'),y,le),no]);
                return p.and(p.mp(p.to(p.ax('d|','y<=x','x<=y'),p.use('bQtotal',y,q)),lt),
                    p.contra('x=y',eq=>[p.rw(eq,h),no]));
            }))));
            const missing=p.contra(max,ex=>[ex,p.take(ex,'x',h=>p.take(p.right(at('x',p.left(h))),'t',t=>
                p.step('.m',[p.to(p.ax('d>=','x','t'),p.mp(p.spec(p.right(h),'t'),p.left(t))),p.right(t)],`~(${max})`)))]);
            const union=p.call('.ext',['k','(Q\\a)Ua','Q'],cover);
            return p.back(p.spec(p.ax('bRdefinition'),'a'),p.and(sub,p.and(nonempty,proper,union,sep,missing)));
        });
    p.lemma('bRtest','给出分割的充分条件','以后把候选集合代入 a，只需证明它非空、漏掉一个有理数，并逐点核对三条性质。',
        [],`Va:(~a={}>~a=Q>(Vk:(k@a>(${local('a','k')})))>a@R)`,()=>allRule(p,'bRcheck','a',3));
}


const shift=(p,a,b,c)=>p.use('bQaddShift',a,b,c);
const comm=(p,a,b)=>p.use('bQaddComm',a,b);
const restore=(p,a,b)=>p.use('bQrestore',a,b);
const congruent=(p,a,b)=>p.use('bZleCong',a,b);
const edges=(p,set,r)=>p.mp(p.spec(allRule(p,'bRedges','a',1),set),r);
const compare=(p,set,r,i,o,h,k)=>p.left(p.mp(p.spec(p.right(p.left(p.right(real(p,set,r)))),i,o),h,k));

function translation(p,minus){
    if(minus){
        p.lemma('bQundo','先加再减去同一项','在 (a+b)−a 和 b 左侧同加 a，得到同一个数。两个方向的不等式都能消去 a。',
            ['$a@Q','$b@Q'],'($a+$b)-$a=$b',(a,b)=>{
                const sum=p.use('bQadd',a,b),sub=p.use('bQsub',sum,a),eq=restore(p,sum,a);
                const refl=p.use('.|i',p.use('bQtotal',sum,sum));
                return p.use('bQanti',sub,b,p.back(shift(p,sub,b,a),p.rw(p.sym(eq),refl,1)),
                    p.back(shift(p,b,sub,a),p.rw(p.sym(eq),refl,-1)));
            });
        p.lemma('bQsubShift','同减一个数保持次序','给两边加回 c，就回到 a 和 b 的比较。',
            ['$a@Q','$b@Q','$c@Q'],'($a-$c<=$b-$c<>$a<=$b)',(a,b,c)=>
                p.use('.<>t',shift(p,p.use('bQsub',a,c),p.use('bQsub',b,c),c),congruent(p,restore(p,a,c),restore(p,b,c))));
    }
    if(!p.fs.deductions.bQrightShift){
        p.lemma('bQrightShift','同加右边的一项保持次序','交换两边的加数，把公共项 c 放到左边消去。',
            ['$a@Q','$b@Q','$c@Q'],'($a+$c<=$b+$c<>$a<=$b)',(a,b,c)=>
                p.use('.<>t',congruent(p,comm(p,a,c),comm(p,b,c)),p.use('.<>s',shift(p,a,b,c))));
    }
}

const pairBody=(u,v,k,op='+')=>`m@${u}&n@${v}&${k}=m${op}n`;
const pairExists=(...args)=>`Em:En:(${pairBody(...args)})`;
const formed=(u,v,op)=>`{z@Q|${pairExists(u,v,'z',op)}}`;
function closure(p,minus){
    const name=minus?'bRdiff':'bRsum',op=minus?'-':'+',noun=minus?'差':'和';
    if(p.fs.deductions[name+'Cut'])return;
    criteria(p);
    translation(p,minus);
    const side=minus?'Q\\v':'v',cut=formed('u',side,op),both=['u@R','v@R'];
    const calc=(a,b)=>p.use(minus?'bQsub':'bQadd',a,b);
    const right=(a,b,c)=>p.use(minus?'bQsubShift':'bQrightShift',a,b,c);
    const second=(v,k,h)=>minus?p.left(p.to(diff(p,'v',k),h)):inside(p,'v',k,v,h);
    const member=k=>p.spec(p.ax(name+'In'),k);
    const join=(i,j,k,q,a,b,eq)=>p.mp(p.spec(allRule(p,name+'Join','ijk',4),i,j,k),q,a,b,eq);
    p.lemma(name+'In',`读出${noun}集中的一对见证`,minus?'减数 n 取自 v 在 Q 中的补集，允许取到有理端点。':'m 和 n 分别来自 u 和 v，且它们的和恰好等于 z。',
        [],`Vz:(z@${cut}<>(z@Q&${pairExists('u',side,'z',op)}))`,
        ()=>p.all('z',()=>p.ax('d{@|}','z','Q',pairExists('u',side,'z',op))));
    p.lemma(name+'Join',`用一对见证证明 k 属于${noun}集`,`已知 k=i${op}j。先用 j 作 n 的见证，再用 i 作 m 的见证。`,
        ['k@Q','i@u',`j@${side}`,`k=i${op}j`],`k@${cut}`,(q,i,j,eq)=>{
            const inner=p.exists('n',`i@u&n@${side}&k=i${op}n`,'j',p.and(i,j,eq));
            return p.back(member('k'),p.and(q,p.exists('m',`En:(${pairBody('u',side,'k',op)})`,'i',inner)));
        });
    p.lemma(name+'Pair',`固定 n，向左和向右移动${noun}集中的点`,
        minus?'若 w≤m−n，则 n+w≤m，故 n+w 属于 u，且 (n+w)−n=w。另取 u 中大于 m 的 t，便有 t−n>m−n。':
            '若 w≤m+n，则 w−n≤m，故 w−n 属于 u。取它与 n 就得到 w。再把 m 换成 u 中更大的 t，和也随之增大。',
        [...both,'k@Q',pairBody('u',side,'k',op)],local(cut,'k'),(u,v,q,h)=>{
            const [i,j,eq]=p.split(h,3),[m,down,next]=p.split(point(p,'u','m',u,i),3),n=second(v,'n',j);
            const low=p.all('w',()=>p.assume('w@Q',w=>p.assume('w<=k',le=>{
                const bound=p.rw(eq,le);
                const arg=minus?'n+w':'w-n';
                const lower=minus?p.rw(restore(p,m,n),p.to(shift(p,w,calc(m,n),n),bound)):
                    p.back(p.use('bDiffLimit',w,n,m),p.rw(comm(p,m,n),bound));
                const rat=minus?p.use('bQadd',n,w):p.use('bQsub',w,n);
                const same=minus?p.use('bQundo',n,w):p.trans(comm(p,rat,n),restore(p,w,n));
                return join(arg,'n','w',w,p.mp(p.spec(down,arg),rat,lower),j,p.sym(same));
            })));
            const high=p.take(next,'t',data=>{
                const t=inside(p,'u','t',u,p.left(data)),term='t'+op+'n';
                const more=p.contra(term+'<=k',le=>[p.to(right(t,m,n),p.rw(eq,le)),p.right(data)]);
                const here=join('t','n',term,calc(t,n),p.left(data),j,p.refl(term));
                return p.exists('s',`s@${cut}&~s<=k`,term,p.and(here,more));
            });
            return p.and(q,low,p.step('.Ecn',[high],'t'));
        });
    p.lemma(name+'Local',`消去${noun}的两个见证`,'把 k 的一组表示代入前表。所得的三条性质都只涉及 k，可以消去 m 和 n。',
        [...both,`k@${cut}`],local(cut,'k'),(u,v,h)=>{
            const [q,pair]=p.split(p.to(member('k'),h),2);
            return p.take(pair,'m',ex=>p.take(ex,'n',data=>p.use(name+'Pair',u,v,q,data)));
        });
    p.lemma(name+'Start',`${noun}集非空`,minus?'取 u 的内点 i 和 v 的外点 j，i−j 就在差集内。':'从两个分割各取一个内点 i、j，i+j 就在和集内。',
        both,`~${cut}={}`,(u,v)=>{
            const e=edges(p,'v',v);
            return p.take(p.left(edges(p,'u',u)),'i',i=>p.take(minus?p.right(e):p.left(e),'j',j=>{
                const q=calc(inside(p,'u','i',u,i),second(v,'j',j));
                return p.use('.=n{}',join('i','j','i'+op+'j',q,i,j,p.refl('i'+op+'j')));
            }));
        });
    const endpoints=['a@Q\\u',minus?'b@v':'b@Q\\v'];
    p.lemma(name+'Bound',`排除端点 a${op}b`,
        minus?'取 u 的外点 a 与 v 的内点 b。若 a−b=m−n，因 b≤n，给两边分别加回 b 和 n 就得到 a≤m。这会把 a 收进 u。':
            '取外点 a、b。若 a+b=m+n，因 n≤b，有 a+n≤a+b=m+n。消去 n 得 a≤m，与 a 在 u 外矛盾。',
        [...both,...endpoints,pairBody('u',side,'a'+op+'b',op)],'a@u',(u,v,out,edge,h)=>{
            const [i,j,eq]=p.split(h,3),[m,down]=p.split(p.left(point(p,'u','m',u,i)),2);
            const a=p.left(p.to(diff(p,'u','a'),out)),n=second(v,'n',j);
            const b=minus?inside(p,'v','b',v,edge):p.left(p.to(diff(p,'v','b'),edge));
            let le;
            if(minus){
                const bn=compare(p,'v',v,'b','n',edge,j),d=calc(a,b);
                const sum=p.back(p.use('bQrightShift',b,n,d),bn);
                le=p.rw(restore(p,m,n),p.rw(eq,p.rw(restore(p,a,b),sum,1)));
            }else{
                const nb=compare(p,'v',v,'n','b',j,edge);
                le=p.to(right(a,m,n),p.rw(eq,p.to(shift(p,n,b,a),nb)));
            }
            return p.mp(p.spec(down,'a'),a,le);
        });
    p.lemma(name+'Miss',`${noun}集漏掉有理数 a${op}b`,`若该集合等于 Q，a${op}b 就有一对见证，前表会推出外点 a 属于 u。`,
        [...both,...endpoints],`~${cut}=Q`,(u,v,out,edge)=>{
            const [a,no]=p.split(p.to(diff(p,'u','a'),out),2);
            const b=minus?inside(p,'v','b',v,edge):p.left(p.to(diff(p,'v','b'),edge));
            return p.contra(`${cut}=Q`,same=>{
                const pair=p.right(p.to(member('a'+op+'b'),p.rw(p.sym(same),calc(a,b))));
                return [p.take(pair,'m',ex=>p.take(ex,'n',h=>p.use(name+'Bound',u,v,out,edge,h))),no];
            });
        });
    p.lemma(name+'Real',`验证${noun}集满足分割判据`,`从 u 和 v 中选好端点，证明集合不等于 Q。再把非空性和每个内点的性质代入判据。`,
        both,`${cut}@R`,(u,v)=>{
            const e=edges(p,'v',v);
            const proper=p.take(p.right(edges(p,'u',u)),'a',a=>p.take(minus?p.left(e):p.right(e),'b',b=>p.use(name+'Miss',u,v,a,b)));
            return inst(p,'bRtest',[cut],p.use(name+'Start',u,v),proper,p.all('k',()=>p.use('>'+name+'Local',u,v)));
        });
    p.lemma(name+'Cut',`分割的${noun}仍是分割`,'概括 u、v，再把它们改名为题面的 x、y。此处只用集合的成员条件。',
        [],`Vx:Vy:(x@R>y@R>${formed('x',minus?'Q\\y':'y',op)}@R)`,()=>{
            const rule=allRule(p,name+'Real','uv',2);
            return p.step('v.Vcn',[p.step('.Vcn',[rule],'x')],'y');
        });
}
export function exercise2819(p){
    closure(p,false);
    return p.finish('收录分割和的封闭性','两个分割的内点两两相加，所得集合属于 R。',()=>p.ax('bRsumCut'));
}
export function exercise2821(p){
    closure(p,true);
    return p.finish('收录分割差的封闭性','被减数取内点，减数取外点，所得集合属于 R。',()=>p.ax('bRdiffCut'));
}

// Use fresh bound names before substituting schematic terms such as $x.
function applyAll(p,name,args,...facts){
    let rule=p.ax(name);
    for(let i=1;i<args.length;i++)rule=p.step('v'.repeat(i)+'.Vcn',[rule],'#arg'+i);
    return p.mp(p.spec(rule,...args),...facts);
}
function operations(p,minus){
    const op=minus?'-':'+',id=minus?'bRsub':'bRadd',noun=minus?'差':'和';
    if(p.fs.deductions[id+'In'])return;
    closure(p,minus);
    const both=['u@R','v@R'],side=minus?'Q\\v':'v',source=minus?'bRdiff':'bRsum';
    const def=(u,v)=>inst(p,'dR'+op,['u','v'],u,v);
    p.lemma(id+'All',`实数的${noun}仍是实数`,`用实数运算的定义，把已经验证的分割写成 x${op}y。`,
        [],`Vx:Vy:(x@R>y@R>(x${op}y)@R)`,()=>p.all('x',()=>p.all('y',()=>p.assume('x@R',x=>p.assume('y@R',y=>
            p.rw(p.sym(inst(p,'dR'+op,['x','y'],x,y)),inst(p,source+'Cut',['x','y'],x,y)))))));
    p.lemma(id,`对两个给定实数取${noun}`,'先改名避开参数中的自由变量，再代入两个实数。',
        ['$x@R','$y@R'],`($x${op}$y)@R`,(x,y)=>applyAll(p,id+'All',['$x','$y'],x,y));
    p.lemma(id+'In',`实数${noun}的成员条件`,`把 k 属于 u${op}v 展开成有理数条件与见证条件。`,
        [],`Vu:Vv:Vk:(u@R>v@R>(k@(u${op}v)<>(k@Q&${pairExists('u',side,'k',op)})))`,
        ()=>p.all('u',()=>p.all('v',()=>p.all('k',()=>p.assume('u@R',u=>p.assume('v@R',v=>
            p.use('.<>t',p.use('.=r@',p.refl('k'),def(u,v)),p.spec(p.ax(source+'In'),'k'))))))));
    p.lemma(id+'Pair',`用两个有理数构造实数${noun}的内点`,`分别核对 i、j 的类型，用它们见证 i${op}j 的成员条件。`,
        [...both,'i@u',`j@${side}`],`(i${op}j)@(u${op}v)`,(u,v,i,j)=>{
            const a=inside(p,'u','i',u,i),b=minus?p.left(p.to(diff(p,'v','j'),j)):inside(p,'v','j',v,j);
            const q=p.use(minus?'bQsub':'bQadd',a,b);
            const h=p.mp(p.spec(allRule(p,source+'Join','ijk',4),'i','j','i'+op+'j'),q,i,j,p.refl('i'+op+'j'));
            return p.rw(p.sym(def(u,v)),h);
        });
    p.lemma(id+'PairAll',`概括构造${noun}的内点所需的四个参数`,'先给出两个分割，再代入各自的见证。',
        [],`Vu:Vv:Vi:Vj:(u@R>v@R>i@u>j@${side}>(i${op}j)@(u${op}v))`,()=>allRule(p,id+'Pair','uvij',4));
}
export function realAddition(p){operations(p,false);}
export function realSubtraction(p){operations(p,true);}

const ray=u=>`{a@Q|a<=${u}&~a=${u}}`;
const image=(p,u,q)=>inst(p,'bRayAll',[u],q);
const below=(p,u,k,q)=>inst(p,'bRayIn',[u,k],q);
const addIn=(p,u,v,k,a,b)=>inst(p,'bRaddIn',[u,v,k],a,b);
const addPair=(p,terms,...args)=>inst(p,'bRaddPairAll',terms,...args);
const leFromNot=(p,a,b,x,y,no)=>p.mp(p.to(p.ax('d|',b+'<='+a,a+'<='+b),p.use('bQtotal',y,x)),no);
export function rays(p){
    if(p.fs.deductions.bRayAll)return;
    criteria(p);
    p.lemma('bQstrict','把严格次序写成反向不等式的否定','有理数可比较。若两向都成立，反对称性就给出相等。',
        ['a@Q','b@Q'],'((a<=b&~a=b)<>~b<=a)',(a,b)=>p.iff(
            p.assume('a<=b&~a=b',h=>p.contra('b<=a',le=>[p.use('bQanti',a,b,p.left(h),le),p.right(h)])),
            p.assume('~b<=a',no=>p.and(leFromNot(p,'a','b',a,b,no),p.contra('a=b',eq=>[
                p.rw(eq,p.use('.|i',p.use('bQtotal',a,a)),1),no])))));
    p.lemma('bRayIn','有理数嵌入（embedding）的成员条件','下集收入所有严格小于 u 的有理数 k。把 k≤u 且 k≠u 改写成 ¬(u≤k)。',
        [],'Vu:Vk:(u@Q>(k@{a@Q|a<=u&~a=u}<>(k@Q&~u<=k)))',()=>p.all('u',()=>p.all('k',()=>p.assume('u@Q',u=>{
            const sep=p.spec(p.ax('vd{@|}','a','a','Q','a<=u&~a=u'),'k');
            const rule=allRule(p,'bQstrict','ab',2);
            return p.use('.<>t',sep,p.iff(
                p.assume('k@Q&(k<=u&~k=u)',h=>p.and(p.left(h),p.to(p.mp(p.spec(rule,'k','u'),p.left(h),u),p.right(h)))),
                p.assume('k@Q&~u<=k',h=>p.and(p.left(h),p.back(p.mp(p.spec(rule,'k','u'),p.left(h),u),p.right(h))))));
        }))));
    p.lemma('bRayLocal','端点 u 以下的点构成下集，且没有最大元','若 w≤k<u，则 w<u。在 k 与 u 之间取有理数 t，它仍在下集内。',
        ['u@Q','k@{a@Q|a<=u&~a=u}'],local('{a@Q|a<=u&~a=u}','k'),(u,h)=>{
            const [q,no]=p.split(p.to(below(p,'u','k',u),h),2);
            const down=p.all('w',()=>p.assume('w@Q',w=>p.assume('w<=k',le=>p.back(below(p,'u','w',u),
                p.and(w,p.contra('u<=w',uw=>[p.use('bQtrans',u,w,q,uw,le),no]))))));
            const next=p.take(p.use('bQdense',q,u,no),'t',data=>{
                const [t,gt,lt]=p.split(data,3);
                return p.step('.Ei',[p.and(p.back(below(p,'u','t',u),p.and(t,lt)),gt)],'t');
            });
            return p.and(q,down,next);
        });
    p.lemma('bRayCut','每个有理数都确定一个分割','取一个小于 u 的有理数作内点。端点 u 自己不满足 u<u，所以这个下集不等于 Q。',
        ['u@Q'],'{a@Q|a<=u&~a=u}@R',u=>{
            const start=p.take(p.use('bQlower',u),'t',h=>p.use('.=n{}',p.back(below(p,'u','t',u),h)));
            const proper=p.contra('{a@Q|a<=u&~a=u}=Q',eq=>[p.use('.|i',p.use('bQtotal',u,u)),
                p.right(p.to(below(p,'u','u',u),p.rw(p.sym(eq),u)))]);
            return inst(p,'bRtest',['{a@Q|a<=u&~a=u}'],start,proper,p.all('k',()=>p.use('>bRayLocal',u)));
        });
    p.lemma('bRayAll','概括嵌入的定义域','每个有理数 u 都给出一个实数。',[],'Vu:(u@Q>{a@Q|a<=u&~a=u}@R)',()=>allRule(p,'bRayCut','u',1));
}
export function exercise2838(p){
    rays(p);
    p.lemma('bRcontains','每个有理数都属于某个分割','取 k+1 作端点。因为 0<1，平移 k 后得到 k<k+1。',
        ['k@Q'],'k@Union(R)',k=>{
            const one=p.ax('bQone'),zero=p.ax('bQzero'),q=p.use('bQadd',k,one);
            const gt=p.contra('k+1q<=k',le=>{
                const eq=p.trans(comm(p,k,zero),p.use('bQzeroAdd',k));
                const back=p.back(shift(p,one,zero,k),p.rw(p.sym(eq),le,-1));
                const sign=p.ax('bQonePos');
                return [p.use('bQanti',one,zero,back,p.left(sign)),p.right(sign)];
            });
            const h=p.back(applyAll(p,'bRayIn',['k+1q','k'],q),p.and(k,gt));
            const exists=p.exists('w','w@R&k@w',ray('k+1q'),p.and(image(p,'k+1q',q),h));
            return p.back(p.ax('dUnion','k','w','R'),exists);
        });
    return p.finish('用外延性确定所有分割的并集','并集里的点来自某个分割，因而是有理数。反过来，前表为每个有理数找到了含它的分割。',()=>{
        const same=p.all('k',()=>p.iff(p.assume('k@Union(R)',h=>p.take(p.to(p.ax('dUnion','k','w','R'),h),'w',
            pair=>inside(p,'w','k',p.left(pair),p.right(pair)))),p.ax('>bRcontains')));
        return p.call('.ext',['k','Union(R)','Q'],same);
    });
}

// Each inclusion changes only the parentheses on the three rational witnesses.
export function realAssociativity(p){
    if(p.fs.deductions.bRaddAssocAll)return;
    realAddition(p);
    const real3=['u@R','v@R','r@R'],left='(u+v)+r',right='u+(v+r)';
    for(const forward of [true,false]){
        const id=forward?'bRtoRight':'bRtoLeft',from=forward?left:right,to=forward?right:left;
        const inner=forward?'i@u&j@v&s=i+j':'j@v&h@r&s=j+h';
        const outer=forward?'s@(u+v)&h@r&k=s+h':'i@u&s@(v+r)&k=i+s';
        p.lemma(id+'Triple',forward?'先合并后两个有理数':'先合并前两个有理数',
            forward?'把 s=i+j 代入 k=s+h。由 j+h 属于 v+r，得到 i+(j+h) 属于 u+(v+r)。':
                '把 s=j+h 代入 k=i+s。由 i+j 属于 u+v，得到 (i+j)+h 属于 (u+v)+r。',
            [...real3,outer,inner],`k@(${to})`,(u,v,r,a,b)=>{
                const [first,second,eq]=p.split(a,3),[one,two,same]=p.split(b,3);
                const [i,j,h]=forward?[one,two,second]:[first,one,two];
                const assoc=p.use('bQaddAssoc',inside(p,'u','i',u,i),inside(p,'v','j',v,j),inside(p,'r','h',r,h));
                const target=forward?
                    addPair(p,['u','v+r','i','j+h'],u,p.use('bRadd',v,r),i,applyAll(p,'bRaddPairAll',['v','r','j','h'],v,r,j,h)):
                    applyAll(p,'bRaddPairAll',['u+v','r','i+j','h'],p.use('bRadd',u,v),r,addPair(p,['u','v','i','j'],u,v,i,j),h);
                return p.rw(p.sym(p.trans(p.rw(same,eq),forward?assoc:p.sym(assoc))),target);
            });
        p.lemma(id+'Inner','拆开括号里的和',forward?'由 s 属于 u+v 取出 i、j，保留外层的 h。':'由 s 属于 v+r 取出 j、h，保留外层的 i。',
            [...real3,outer],`k@(${to})`,(u,v,r,a)=>{
                const pair=forward?p.to(addIn(p,'u','v','s',u,v),p.left(p.left(a))):p.to(applyAll(p,'bRaddIn',['v','r','s'],v,r),p.right(p.left(a)));
                return p.take(p.right(pair),forward?'i':'j',ex=>p.take(ex,forward?'j':'h',h=>p.use(id+'Triple',u,v,r,a,h)));
            });
        p.lemma(id,forward?'从左边的和集到右边':'从右边的和集到左边',
            forward?'先确认 u+v 是实数，才能把外层的和拆成 s+h。':'先确认 v+r 是实数，才能把外层的和拆成 i+s。',
            [...real3,`k@(${from})`],`k@(${to})`,(u,v,r,h)=>{
                const def=forward?applyAll(p,'bRaddIn',['u+v','r','k'],p.use('bRadd',u,v),r):
                    addIn(p,'u','v+r','k',u,p.use('bRadd',v,r));
                return p.take(p.right(p.to(def,h)),forward?'s':'i',ex=>p.take(ex,forward?'h':'s',a=>p.use(id+'Inner',u,v,r,a)));
            });
    }
    p.lemma('bRassoc','两边有相同的内点','对任意 k 合并两个方向的成员关系，由外延性得到集合相等。',
        real3,left+'='+right,(...args)=>p.call('.ext',['k',left,right],p.all('k',()=>p.iff(
            p.use('>bRtoRight',...args),p.use('>bRtoLeft',...args)))));
    p.lemma('bRaddAssocAll','实数加法结合律','对三个分割全称概括，保留各自属于 R 的条件。',
        [],'Vu:Vv:Vr:(u@R>v@R>r@R>(u+v)+r=u+(v+r))',()=>allRule(p,'bRassoc','uvr',3));
}
export function exercise2834(p){
    realAssociativity(p);
    return p.finish('代入题面的三个实数','将 u、v、r 换成题目的三个参数，逐一使用实数前提。',
        (...args)=>applyAll(p,'bRaddAssocAll',['$x','$y','$z'],...args));
}

// Work with open rays before introducing the symbol Q2R. Here u and v are
// ordinary variables, distinct from the bound variable a in the separator.
export function rayAddition(p){
    if(p.fs.deductions.bRayAddAll)return;
    realAddition(p);
    rays(p);
    const x=ray('u'),y=ray('v'),sum=ray('u+v'),both=['u@Q','v@Q'];
    const target=`k@(${x}+${y})`;
    p.lemma('bRayPair','两个内点的和低于端点和','若 u+v≤m+n，由 n≤v 得 m+n≤m+v，消去 v 就有 u≤m，与 m<u 矛盾。',
        [...both,pairBody(x,y,'k')],`k@${sum}`,(u,v,data)=>{
            const [i,j,eq]=p.split(data,3),[m,sm]=p.split(p.to(below(p,'u','m',u),i),2);
            const [n,sn]=p.split(p.to(below(p,'v','n',v),j),2);
            const uv=p.use('bQadd',u,v),mn=p.use('bQadd',m,n);
            const lt=p.contra('u+v<=k',le=>{
                const nv=leFromNot(p,'n','v',n,v,sn);
                const mv=p.use('bQtrans',uv,mn,p.use('bQadd',m,v),p.rw(eq,le),p.to(shift(p,n,v,m),nv));
                return [p.to(p.use('bQrightShift',u,m,v),mv),sm];
            });
            return p.back(below(p,'u+v','k',uv),p.and(p.rw(p.sym(eq),mn),lt));
        });
    p.lemma('bRayForward','从两个下集的和到端点和的下集','把 k 拆成 m+n，再用前表比较它与 u+v。',
        [...both,target],`k@${sum}`,(u,v,h)=>{
            const def=addIn(p,x,y,'k',image(p,'u',u),image(p,'v',v));
            return p.take(p.right(p.to(def,h)),'m',ex=>p.take(ex,'n',data=>p.use('bRayPair',u,v,data)));
        });
    p.lemma('bRaySplit','选择第一个加数 t','取 k−v<t<u。若 v≤k−t，给两边加 t 得 t+v≤k，移项得 t≤k−v，矛盾。因此 k−t<v。',
        [...both,'k@Q','t@Q&~t<=k-v&~u<=t'],target,(u,v,k,data)=>{
            const [t,gt,lt]=p.split(data,3),q=p.use('bQsub',k,t);
            const small=p.contra('v<=k-t',le=>{
                const tv=p.rw(restore(p,k,t),p.to(shift(p,v,q,t),le));
                const vt=p.rw(comm(p,t,v),tv);
                return [p.back(shift(p,t,p.use('bQsub',k,v),v),p.rw(p.sym(restore(p,k,v)),vt,-1)),gt];
            });
            const a=p.back(below(p,'u','t',u),p.and(t,lt)),b=p.back(below(p,'v','k-t',v),p.and(q,small));
            return p.rw(restore(p,k,t),addPair(p,[x,y,'t','k-t'],image(p,'u',u),image(p,'v',v),a,b));
        });
    p.lemma('bRayReverse','给两个加数都留出余量','由 k<u+v 知 k−v<u。有理数稠密性给出介于 k−v 与 u 之间的 t，这时 t 和 k−t 分别落在两个下集中。',
        [...both,`k@${sum}`],target,(u,v,h)=>{
            const [k,lt]=p.split(p.to(below(p,'u+v','k',p.use('bQadd',u,v)),h),2),sub=p.use('bQsub',k,v);
            const gap=p.contra('u<=k-v',le=>[p.rw(comm(p,v,u),p.rw(restore(p,k,v),p.to(shift(p,u,sub,v),le))),lt]);
            return p.take(p.use('bQdense',sub,u,gap),'t',data=>p.use('bRaySplit',u,v,k,data));
        });
    p.lemma('bRayAdd','两个有理端点的下集相加','对任意 k 合并两个方向的包含关系，得到显式下集的等式。',
        both,`${x}+${y}=${sum}`,(u,v)=>p.call('.ext',['k',x+'+'+y,sum],p.all('k',()=>p.iff(
            p.use('>bRayForward',u,v),p.use('>bRayReverse',u,v)))));
    p.lemma('bRayAddAll','概括有理端点','将两个端点都全称化，保留有理数条件。',
        [],`Vu:Vv:(u@Q>v@Q>${x}+${y}=${sum})`,()=>allRule(p,'bRayAdd','uv',2));
}

// The original dQ2R is a primitive rule with a fixed binder a. Its arguments
// must be free of a when specializing a quantified open-ray theorem.
const freshQ=t=>'#nf('+t+',a)';
const namedRay=(p,t,q)=>p.fs.deductions.dQ2R.conditions.length?p.use('dQ2R',q):inst(p,'dQ2R',[t],q);
export function rationalEmbedding(p){
    if(p.fs.deductions.bQ2R)return;
    rays(p);
    if(p.fs.deductions.dQ2R.conditions.length){
        const x=freshQ('$x');
        p.lemma('bQ2R','把下集写回嵌入记号','定义把 a 用作约束变量，代入的端点不能含自由的 a。',
            [x+'@Q'],`Q2R(${x})@R`,q=>p.rw(p.sym(namedRay(p,x,q)),image(p,x,q)));
        return;
    }
    p.lemma('bQ2RAll','有理数嵌入实数','将端点 u 的下集写成 Q2R(u)，再概括 u。',
        [],'Vu:(u@Q>Q2R(u)@R)',()=>p.all('u',()=>p.assume('u@Q',q=>p.rw(p.sym(namedRay(p,'u',q)),image(p,'u',q)))));
    p.lemma('bQ2R','代入任意有理数','由 x 属于 Q 得到 Q2R(x) 属于 R。',['$x@Q'],'Q2R($x)@R',q=>inst(p,'bQ2RAll',['$x'],q));
}
export function embeddingAddition(p){
    if(p.fs.deductions.bQ2RAdd)return;
    rationalEmbedding(p);
    rayAddition(p);
    const named=(u,v,a,b)=>{
        const def=p.use('.=r+',namedRay(p,u,a),namedRay(p,v,b));
        const sum=namedRay(p,u+'+'+v,p.use('bQadd',a,b));
        return p.trans(def,applyAll(p,'bRayAddAll',[u,v],a,b),p.sym(sum));
    };
    if(p.fs.deductions.dQ2R.conditions.length){
        const x=freshQ('$x'),y=freshQ('$y');
        p.lemma('bQ2RAdd','把三个下集写回嵌入记号','两个端点和它们的和都不能含自由的 a，这样代入时才不会被筛选变量约束。',
            [x+'@Q',y+'@Q'],`Q2R(${x})+Q2R(${y})=Q2R(${x}+${y})`,(a,b)=>named(x,y,a,b));
        return;
    }
    p.lemma('bQ2RAddAll','嵌入保持加法','把两个加数及其和的下集都换成嵌入记号，然后概括端点。',
        [],'Vu:Vv:(u@Q>v@Q>Q2R(u)+Q2R(v)=Q2R(u+v))',()=>p.all('u',()=>p.all('v',()=>
            p.assume('u@Q',a=>p.assume('v@Q',b=>named('u','v',a,b))))));
    p.lemma('bQ2RAdd','对给定有理数使用保加性','依次代入两个有理数。',['$x@Q','$y@Q'],'Q2R($x)+Q2R($y)=Q2R($x+$y)',
        (a,b)=>applyAll(p,'bQ2RAddAll',['$x','$y'],a,b));
}
export function exercise2832(p){
    embeddingAddition(p);
    return p.finish('收录有理数嵌入的保加性','对题面给出的两个有理数应用下集相加的结论。',(a,b)=>p.use('bQ2RAdd',a,b));
}

// Requires dRn. The literal uses x where dQ2R uses a.
const zeroIn=(p,k)=>p.spec(p.ax('bRzeroIn'),k);
export function realZero(p){
    if(p.fs.deductions.bRzeroIn)return;
    rays(p);
    p.lemma('bRzeroRay','实数零对应以有理数零为端点的下集','两个筛选集的变量分别叫 x 和 a。对同一个有理数 k 检查成员条件，就得到相同的式子。',
        [],'0r='+ray('0q'),()=>{
            const at=v=>p.spec(p.ax('vd{@|}',v,v,'Q',v+'<=0q&~'+v+'=0q'),'k');
            const all=p.all('k',()=>p.use('.<>t',at('x'),p.use('.<>s',at('a'))));
            return p.trans(p.ax('dR0'),p.call('.ext',['k','{x@Q|x<=0q&~x=0q}',ray('0q')],all));
        });
    p.lemma('bRzero','实数零属于 R','有理数 0q 的下集是分割。',[],'0r@R',()=>
        p.rw(p.sym(p.ax('bRzeroRay')),image(p,'0q',p.ax('bQzero'))));
    p.lemma('bRzeroIn','实数零恰好收入负有理数','k 属于 0r 当且仅当 k 是有理数且 0q≤k 不成立。',
        [],'Vk:(k@0r<>(k@Q&~0q<=k))',()=>p.all('k',()=>p.rw(p.sym(p.ax('bRzeroRay')),below(p,'0q','k',p.ax('bQzero')))));
}
export function realNonnegative(p){
    if(p.fs.deductions.bRnonnegAll)return;
    realZero(p);
    p.lemma('bRnonnegAll','非负实数包含零分割','先把 u≥0r 读成 0r≤u。两个对象都是实数，实数次序就是下集的包含关系。',
        [],'Vu:(u@R>u>=0r>0r<u)',()=>p.all('u',()=>p.assume('u@R',r=>p.assume('u>=0r',ge=>
            p.to(p.call('dR<=',['0r','u'],p.ax('bRzero'),r),p.to(p.ax('d>=','u','0r'),ge))))));
    p.lemma('bRnonneg','把非负条件换成包含关系','这里的 < 是集合包含符号，允许两个集合相等。',
        ['$x@R','$x>=0r'],'0r<$x',(x,h)=>inst(p,'bRnonnegAll',['$x'],x,h));
    p.lemma('bRnegativeIn','非负分割收入每个负有理数','先把 k 放入零分割，再用包含关系得到 k 属于 u。',
        [],'Vu:Vk:(u@R>u>=0r>k@Q>~0q<=k>k@u)',()=>p.all('u',()=>p.all('k',()=>p.assume('u@R',u=>p.assume('u>=0r',h=>{
            const all=p.to(p.ax('d<','0r','k','u'),p.use('bRnonneg',u,h));
            return p.assume('k@Q',k=>p.assume('~0q<=k',no=>p.mp(p.spec(all,'k'),p.back(zeroIn(p,'k'),p.and(k,no)))));
        })))));
}

export function realCommutativity(p){
    if(p.fs.deductions.bRaddComm)return;
    realAddition(p);
    p.lemma('bRswapPair','交换和的两个见证','由 m+n=n+m，原来的两个见证换个顺序就能证明 k 属于 v+u。',
        ['u@R','v@R',pairBody('u','v','k')],'k@(v+u)',(u,v,h)=>{
            const [i,j,eq]=p.split(h,3);
            const order=comm(p,inside(p,'u','m',u,i),inside(p,'v','n',v,j));
            return p.rw(p.sym(p.trans(eq,order)),applyAll(p,'bRaddPairAll',['v','u','n','m'],v,u,j,i));
        });
    p.lemma('bRswap','交换加数后内点不变','取出 k 的两个见证，按相反顺序使用。',
        ['u@R','v@R','k@(u+v)'],'k@(v+u)',(u,v,h)=>p.take(p.right(p.to(addIn(p,'u','v','k',u,v),h)),'m',
            ex=>p.take(ex,'n',pair=>p.use('bRswapPair',u,v,pair))));
    p.lemma('bRaddCommAll','实数加法交换律','交换两次就回到原来的和集，因而两个和集互相包含。',
        [],'Vu:Vv:(u@R>v@R>u+v=v+u)',()=>p.all('u',()=>p.all('v',()=>p.assume('u@R',u=>p.assume('v@R',v=>{
            const swap=p.step('v.Vcn',[allRule(p,'bRswap','uvk',3)],'#v');
            return p.call('.ext',['k','u+v','v+u'],p.all('k',()=>p.iff(
                p.use('>bRswap',u,v),p.mp(p.spec(swap,'v','u','k'),v,u))));
        })))));
    p.lemma('bRaddComm','交换任意两个实数','代入要交换的两个实数。',['$x@R','$y@R'],'$x+$y=$y+$x',
        (x,y)=>applyAll(p,'bRaddCommAll',['$x','$y'],x,y));
}
const downAt=(p,info,w,q,le)=>p.mp(p.spec(p.right(p.left(info)),w),q,le);
const qZeroRight=(p,a)=>p.trans(comm(p,a,p.ax('bQzero')),p.use('bQzeroAdd',a));
export function realAddZero(p){
    if(p.fs.deductions.bRaddZero)return;
    realAddition(p);
    realZero(p);
    p.lemma('bRzeroPair','加负有理数仍在原分割中','若 m 属于 u、n 属于零分割，就有 n<0，故 k=m+n≤m。由向下封闭，k 属于 u。',
        ['u@R',pairBody('u','0r','k')],'k@u',(u,h)=>{
            const [i,j,eq]=p.split(h,3),info=point(p,'u','m',u,i),m=p.left(p.left(info));
            const [n,no]=p.split(p.to(zeroIn(p,'n'),j),2),zero=p.ax('bQzero');
            const le=p.to(shift(p,n,zero,m),leFromNot(p,'n','0q',n,zero,no));
            return p.rw(p.sym(eq),downAt(p,info,'m+n',p.use('bQadd',m,n),p.rw(qZeroRight(p,m),le)));
        });
    p.lemma('bRzeroForward','加零后没有新增的内点','取出和集的见证，第二个见证必为负数。',
        ['u@R','k@(u+0r)'],'k@u',(u,h)=>p.take(p.right(p.to(addIn(p,'u','0r','k',u,p.ax('bRzero')),h)),'m',
            ex=>p.take(ex,'n',pair=>p.use('bRzeroPair',u,pair))));
    p.lemma('bRzeroBack','把原内点写成更大的内点加一个负数','0q 不属于 0r，不能把 k 写成 k+0q。取 u 中大于 k 的 t，便有 k−t<0，且 t+(k−t)=k。',
        ['u@R','k@u'],'k@(u+0r)',(u,h)=>{
            const info=point(p,'u','k',u,h),k=p.left(p.left(info));
            return p.take(p.right(info),'t',pair=>{
                const i=p.left(pair),t=inside(p,'u','t',u,i),sub=p.use('bQsub',k,t);
                const neg=p.contra('0q<=k-t',le=>{
                    const order=p.to(shift(p,p.ax('bQzero'),sub,t),le);
                    return [p.to(congruent(p,qZeroRight(p,t),restore(p,k,t)),order),p.right(pair)];
                });
                const j=p.back(zeroIn(p,'k-t'),p.and(sub,neg));
                return p.rw(restore(p,k,t),addPair(p,['u','0r','t','k-t'],u,p.ax('bRzero'),i,j));
            });
        });
    p.lemma('bRaddZeroAll','实数加零不变','两边的内点相同，按外延性得到 u+0r=u。',
        [],'Vu:(u@R>u+0r=u)',()=>p.all('u',()=>p.assume('u@R',u=>p.call('.ext',['k','u+0r','u'],
            p.all('k',()=>p.iff(p.use('>bRzeroForward',u),p.use('>bRzeroBack',u)))))));
    p.lemma('bRaddZero','消去右侧的零','代入任意实数 x。',['$x@R'],'$x+0r=$x',x=>inst(p,'bRaddZeroAll',['$x'],x));
}

// Additional prerequisites for the inverse law: bounds(p), differences(p),
// grid(p). Only its rational grid lemmas are used, with no Cauchy definitions.
export function realNegation(p){
    if(p.fs.deductions.bRaddNeg)return;
    realAddition(p);
    realSubtraction(p);
    realZero(p);
    const sum='u+(0r-u)',goal='k@('+sum+')',outer='m@u&b@(0r-u)&k=m+b';
    const zero=()=>p.ax('bRzero'),negative=u=>p.use('bRsub',zero(),u);
    const grid=i=>`(s+Q((Z((${i},0)),Z((n+1,0)))))`,mesh='Q((+1,Z((n+1,0))))';
    p.lemma('bRnegPair','一对内外点给出的和严格小于零',
        '把 k 写成 m+(i−j)，其中 i<0，m 在 u 内，j 在 u 外。由 m≤j 得 k≤j+(i−j)=i，故 k<0。',
        ['u@R',outer,'i@0r&j@Q\\u&b=i-j'],'k@0r',(u,first,second)=>{
            const [a,b,eq]=p.split(first,3),[c,d,same]=p.split(second,3);
            const m=inside(p,'u','m',u,a),j=p.left(p.to(diff(p,'u','j'),d));
            const sub=inside(p,'0r-u','b',negative(u),b),i=point(p,'0r','i',zero(),c);
            const order=compare(p,'u',u,'m','j',a,d);
            const bound=p.back(p.use('bQrightShift',m,j,sub),order);
            const collapse=p.trans(p.use('.=r+',p.refl('j'),same),restore(p,p.left(p.left(i)),j));
            return downAt(p,i,'k',p.rw(p.sym(eq),p.use('bQadd',m,sub)),p.to(congruent(p,p.sym(eq),collapse),bound));
        });
    p.lemma('bRnegInner','展开差集的见证','从 b 属于 0r−u 取出负数 i 和 u 的外点 j，代入前表。',
        ['u@R',outer],'k@0r',(u,h)=>{
            const def=inst(p,'bRsubIn',['0r','u','b'],zero(),u);
            return p.take(p.right(p.to(def,p.right(p.left(h)))),'i',ex=>p.take(ex,'j',pair=>p.use('bRnegPair',u,h,pair)));
        });
    p.lemma('bRnegForward','和集包含在零分割中','从 k 所在的和集取出两个见证，再展开第二个见证所属的差集。',
        ['u@R',goal],'k@0r',(u,h)=>p.take(p.right(p.to(addIn(p,'u','0r-u','k',u,negative(u)),h)),'m',
            ex=>p.take(ex,'b',pair=>p.use('bRnegInner',u,pair))));
    p.lemma('bRnegAcross','跨过分割的一步给出所需的见证',
        '设 c 在分割内，c+h 在外，且 k+h<0。取负数 (c+h)+(k−c)，它等于 k+h。减去外点 c+h 得 k−c，再加上内点 c 就得到 k。',
        ['u@R','k@Q','h@Q','(k+h)@0r','c@u','~(c+h)@u'],goal,(u,k,h,small,at,miss)=>{
            const c=inside(p,'u','c',u,at),o=p.use('bQadd',c,h),d=p.use('bQsub',k,c);
            const outside=p.back(diff(p,'u','c+h'),p.and(o,miss));
            const eq=p.trans(p.use('.=r+',comm(p,c,h),p.refl('k-c')),p.use('bQaddAssoc',h,c,d),
                p.use('.=r+',p.refl('h'),restore(p,k,c)),comm(p,h,k));
            const pair=inst(p,'bRsubPairAll',['0r','u','(c+h)+(k-c)','c+h'],zero(),u,p.rw(p.sym(eq),small),outside);
            const other=p.rw(p.use('bQundo',o,d),pair);
            return p.rw(restore(p,k,c),addPair(p,['u','0r-u','c','k-c'],u,negative(u),at,other));
        });
    const hyp=['u@R','k@Q','s@u','n@N',`(k+${mesh})@0r`];
    const meshQ=n=>p.left(p.left(p.use('bQrecip',n)));
    p.lemma('bRnegMarch','若 k 不在和集里，每一步都留在分割内',
        '从内点 s 出发，步长取 h=1/(n+1)。若第 x 步在分割内而下一步在外，前表就会把 k 放进和集。由归纳法，每个网格点都在分割内。',
        [...hyp,'~'+goal],`Vx:(x@N>${grid('x')}@u)`,(u,k,start,n,small,no)=>{
            const s=inside(p,'u','s',u,start);
            const base=p.rw(p.sym(p.use('bQgridZero',s,n)),start);
            const rule=allRule(p,'bRnegAcross','hc',6);
            const step=p.all('x',()=>p.assume('x@N',x=>p.assume(grid('x')+'@u',at=>{
                const edge=p.absurd('('+grid('x')+'+'+mesh+')@u',out=>[
                    p.mp(p.spec(rule,mesh,grid('x')),u,k,meshQ(n),small,at,out),no]);
                return p.rw(p.sym(p.use('bQgridStep',s,n,x)),edge);
            })));
            return p.call('apn5',[grid('w')+'@u','w'],base,step);
        });
    p.lemma('bRnegFar','网格终会达到外点的高度',
        '取外点 o。网格中有一点不低于 o，若它仍在分割内，向下封闭就会把 o 收进来。',
        [...hyp,'o@Q\\u'],goal,(u,k,start,n,small,out)=>p.absurd(goal,no=>{
            const s=inside(p,'u','s',u,start),[o,miss]=p.split(p.to(diff(p,'u','o'),out),2);
            const all=p.use('bRnegMarch',u,k,start,n,small,no);
            const far=p.use('bQgridFar',s,n,o);
            const forced=p.take(far,'i',h=>{
                const at=p.mp(p.spec(all,'i'),p.left(h));
                return downAt(p,point(p,'u',grid('i'),u,at),'o',o,p.right(h));
            });
            return [forced,miss];
        }));
    p.lemma('bRnegMesh','把步长限制在 k 与零之间','选 k<t<0。只要 h≤t−k，就有 k+h≤t<0。取一个内点作起点，再取一个外点限制网格的高度。',
        ['u@R','k@Q','t@Q&~t<=k&~0q<=t','n@N&'+mesh+'<=t-k'],goal,(u,k,pair,data)=>{
            const [t,,lt]=p.split(pair,3),n=p.left(data),h=meshQ(n),both=edges(p,'u',u);
            const le=p.use('bQshiftLe',k,k,t,h,p.use('.|i',p.use('bQtotal',k,k)),p.right(data));
            const kh=p.use('bQadd',k,h);
            const small=p.back(zeroIn(p,'k+'+mesh),p.and(kh,p.contra('0q<=k+'+mesh,ge=>[
                p.use('bQtrans',p.ax('bQzero'),kh,t,ge,le),lt])));
            return p.take(p.left(both),'s',s=>p.take(p.right(both),'o',o=>p.use('bRnegFar',u,k,s,n,small,o)));
        });
    p.lemma('bRnegGap','为正间距选步长','用 e 表示正间距，另用 n 表示分母中的自然数，以免束缚间距表达式中的 k。',
        ['e@Q','0q<=e','~e=0q'],'En:(n@N&'+mesh+'<=e)',(...facts)=>p.step('.Ecn',[p.use('bQarch',...facts)],'n'));
    p.lemma('bRnegReverse','每个负有理数都在和集里','先在 k 和零之间取 t。再对正数 t−k 用阿基米德性质，选一个不超过它的单位分数作步长。',
        ['u@R','k@0r'],goal,(u,at)=>{
            const [k,lt]=p.split(p.to(zeroIn(p,'k'),at),2);
            return p.take(p.use('bQdense',k,p.ax('bQzero'),lt),'t',pair=>{
                const gap=p.use('bQgap',k,p.left(p.left(pair)),p.right(p.left(pair)));
                return p.take(p.mp(p.spec(allRule(p,'bRnegGap','e',3),'t-k'),...p.split(gap,3)),'n',data=>p.use('bRnegMesh',u,k,pair,data));
            });
        });
    p.lemma('bRaddNegAll','实数与其相反数之和等于零','对任意 k，和集与零分割的成员条件等价。由外延性得到等式。',
        [],'Vu:(u@R>u+(0r-u)=0r)',()=>p.all('u',()=>p.assume('u@R',u=>p.call('.ext',['k',sum,'0r'],
            p.all('k',()=>p.iff(p.use('>bRnegForward',u),p.use('>bRnegReverse',u)))))));
    p.lemma('bRaddNeg','消去一对相反数','用任意实数 x 代入。',['$x@R'],'$x+(0r-$x)=0r',x=>inst(p,'bRaddNegAll',['$x'],x));
}
