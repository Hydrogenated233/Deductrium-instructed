// 2855. All bQ... rules are supplied by the preceding arithmetic worksheets.
const good='Cauchy(l)&Rising(l)', image='Cauchy2R(l)';
const hit=(q,n,y)=>'('+y+'@Q&('+n+','+y+')@l&~'+q+'>='+y+')';
const below=(q,n='n')=>'('+n+'@N&Ey:'+hit(q,n,'y')+')';
const value=(n,y)=>'('+y+'@Q&('+n+','+y+')@l)';
const functionAt=n=>'E!q:'+value(n,'q');
const positive='(e@Q&e>=0q&~e=0q)';
const indices=n=>'(u@N&v@N&u>='+n+'&v>='+n+')';
const close=e=>'Vlu:Vlv:((u,lu)@l>(v,lv)@l>(lu-lv)*(lu-lv)<='+e+')';
const tail=(n,e)=>'Vu:Vv:('+indices(n)+'>'+close(e)+')';
const eventually=e=>'En:(n@N&'+tail('n',e)+')';
const rising='Vu:Vv:Va:Vb:(((u,a)@l&(v,b)@l&u<=v)>a<=b)';
const clauses='(Vn:(n@N>'+functionAt('n')+'))&Ve:('+positive+'>'+eventually('e')+')';
const order=a=>'Vx:Vy:(x@'+a+'>y@Q\\'+a+'>(x<=y&~x=y))';
const max=a=>'Ex:(x@'+a+'&Vy:(y@'+a+'>x>=y))';
const cut=a=>'('+a+'<Q&(~'+a+'={}&~'+a+'=Q&(Q\\'+a+')U'+a+'=Q&('+order(a)+')&~('+max(a)+')))';
const mesh=n=>'Q((+1,Z(('+n+'+1,0))))';
const grid=(n,k)=>'(s+Q((Z(('+k+',0)),Z(('+n+'+1,0)))))';
const goal='Ex:(Cauchy(x)&Rising(x)&Cauchy2R(x)=r)';

export function limits(p){
    const lemma=p.lemma.bind(p);
    const spec=(name,...terms)=>p.spec(p.ax(name),...terms);
    const diff=(a,t)=>spec('bLimDiff',a,t);
    const data=(a,fact)=>p.to(spec('bLimReal',a),fact);
    const mem=(g,q)=>p.spec(p.use('bLimMem',g),q);
    const wider=(g,n,yn,y,rat,at,q,rq,lt)=>{
        const pair=p.and(rat,at,p.back(p.use('.<>rn',p.ax('d>=',q,y)),lt));
        const exists=p.exists('y',hit(q,n,'y'),y,pair);
        return p.back(mem(g,q),p.and(rq,p.exists('n',below(q),n,p.and(yn,exists))));
    };
    const le=(a,b,notBack)=>p.mp(p.use(':d|,<<.<>1',p.use('bQtotal',b,a)),notBack);
    const reject=(formula,fn)=>p.contra(formula,h=>[h,fn(h,'~('+formula+')')]);
    const impossible=(a,b,result)=>p.step('.m',[a,b],result);
    const ge=(i,j,lt)=>p.back(p.ax('d>=',i,j),lt);
    const fromGe=(i,j,ij)=>p.to(p.ax('d>=',j,i),ij);
    const nl=(i,ni)=>p.call('.<=i',[i],ni);
    const succ=(i,ni)=>p.mp(spec('apn2',i),ni);
    const zero=()=>p.ax('apn1');
    const some=(g,n,nn)=>{
        const f=p.left(p.use('bLimData',g));
        return p.left(p.to(p.ax('dE!','q','t',value(n,'q')),p.mp(p.spec(f,n),nn)));
    };

    lemma('bLimDiff','从补集中取出两个条件','有理数 t 在 a 的补集中，恰好说明 t 属于 Q 且不属于 a。',
        [],'Va:Vt:(t@Q\\a<>(t@Q&~t@a))',()=>p.all('a',()=>p.all('t',()=>
            p.use('.<>t',p.use('.=r@',p.refl('t'),p.ax('d\\','Q','t','a')),p.ax('d{@|}','t','Q','~t@a')))));
    lemma('bLimReal','展开实数分割','先把属于 Pow(Q) 改写成包含关系，再展开分割条件。两个方向都要用到这条等价式。',
        [],'Va:(a@R<>'+cut('a')+')',()=>p.all('a',()=>{
            const def=p.use('.=r@',p.refl('a'),p.ax('dR'));
            const sep=p.ax('d{@|}','a','Pow(Q)','DdkCut(a)');
            return p.use('.<>t',p.use('.<>t',def,sep),p.use('.<>r&',p.ax('dPow','a','Q'),p.use('.Ve',p.ax('ddkCut'))));
        }));
    lemma('bLimData','取出数列和柯西条件','单调性定义已给出 l 是 N 与 Q 的直积的子集。有了这个条件，才能展开 Cauchy(l)。',
        [good],clauses,g=>{
            const graph=p.left(p.to(spec('dRising','l'),p.right(g)));
            return p.to(p.mp(spec('dCauchy','l'),graph),p.left(g));
        });
    lemma('bLimMem','用一项见证点属于分割','q 属于所得分割，当且仅当 q 是有理数，且有一项 y 严格大于 q。这里只需找到一个这样的下标 n。',
        [good],'Vq:(q@'+image+'<>(q@Q&En:'+below('q')+'))',g=>{
            const def=p.mp(spec('dCauchy2R','l'),g);
            return p.all('q',()=>p.use('.<>t',p.use('.=r@',p.refl('q'),def),
                p.ax('d{@|}','q','Q','En:'+below('q'))));
        });
    lemma('bLimStart','第零项以下有点','第零项存在，取一个比它小的有理数。这个点就在所得分割中。',
        [good],'~'+image+'={}',g=>p.take(some(g,'0',zero()),'b',pair=>
            p.take(p.use('bQlower',p.left(pair)),'t',lower=>p.use('.=n{}',
                wider(g,'0',zero(),'b',p.left(pair),p.right(pair),'t',p.left(lower),p.right(lower))))));
    lemma('bLimBound','用一项加一控制全列','取平方误差不超过 1 的起点 n，记第 n 项为 a。较早的项不超过 a，后面的项与 a 的差的平方至多为 1。',
        [good,'n@N',value('n','a'),tail('n','1q'),'k@N',value('k','b')],'b<=a+1q',
        (g,nn,at,near,nk,bt)=>{
            const ra=p.left(at),rb=p.left(bt);
            return p.either(p.call('.<=|>=',['k','n'],nk,nn),early=>{
                const up=p.use('bQupOne',ra);
                const mono=p.right(p.to(spec('dRising','l'),p.right(g)));
                const terms=p.step('.Vcn',[p.spec(mono,'k','n')],'t');
                const ab=p.mp(p.spec(p.use('.Vs',terms),'a','b'),p.and(p.right(bt),p.right(at),early));
                return p.use('bQtrans',rb,ra,p.left(up),ab,p.right(up));
            },late=>{
                const idx=p.and(nk,nn,ge('k','n',late),ge('n','n',nl('n',nn)));
                const pair=p.mp(p.spec(near,'k','n'),idx);
                return p.use('bQsqOne',ra,rb,p.mp(p.spec(pair,'b','a'),p.right(bt),p.right(at)));
            });
        });
    lemma('bLimOmit','上界不能落在分割里','如果分割等于 Q，上界 a+1q 也得属于分割。定义就会要求某一项比上界还大。',
        [good,'n@N',value('n','a'),tail('n','1q')],'~'+image+'=Q',(g,nn,at,near)=>
            reject(image+'=Q',(eq,no)=>{
                const inside=p.rw(p.sym(eq),p.left(p.use('bQupOne',p.left(at))));
                const info=p.to(mem(g,'a+1q'),inside);
                return p.take(p.right(info),'k',term=>p.take(p.right(term),'b',fact=>{
                    const bound=p.use('bLimBound',g,nn,at,near,p.left(term),p.left(fact));
                    return impossible(ge('a+1q','b',bound),p.right(fact),no);
                }));
            }));
    lemma('bLimProper','选取误差为一的尾段','先由柯西条件选起点 n，再由函数条件取出第 n 项。排除分割等于 Q 后，这两个见证都可以消去。',
        [good],'~'+image+'=Q',g=>{
            const pos=p.ax('bQonePos');
            const one=p.and(p.ax('bQone'),ge('1q','0q',p.left(pos)),p.right(pos));
            const exists=p.mp(p.spec(p.right(p.use('bLimData',g)),'1q'),one);
            return p.take(exists,'n',block=>p.take(some(g,'n',p.left(block)),'a',at=>
                p.use('bLimOmit',g,p.left(block),at,p.right(block))));
        });
    const local='(Vy:(y@Q\\'+image+'>(x<=y&~x=y)))&Et:(t@'+image+'&~t<=x)';
    lemma('bLimLocal','沿同一项比较外点并提高内点','设第 k 项 b 严格大于 x。外点 y 不能低于 b，否则 b 也见证 y 入集。在 x 与 b 之间再取一个有理数 t，就得到更大的内点。',
        [good,'x@Q','k@N',hit('x','k','b')],local,(g,rx,nk,fact)=>{
            const [rb,at,lt]=p.split(fact,3);
            const belowB=p.to(p.use('.<>rn',p.ax('d>=','x','b')),lt);
            const outside=p.all('w',()=>p.assume('w@Q\\'+image,other=>{
                const info=p.to(diff(image,'w'),other),ry=p.left(info);
                const by=p.absurd('b<=w',less=>[wider(g,'k',nk,'b',rb,at,'w',ry,less),p.right(info)]);
                const strict=p.contra('w<=x',back=>[p.use('bQtrans',rb,ry,rx,by,back),belowB]);
                return p.and(le(rx,ry,strict),p.contra('x=w',eq=>[p.rw(p.sym(eq),by),belowB]));
            }));
            const larger=p.take(p.use('bQdense',rx,rb,belowB),'t',mid=>{
                const [rt,above,less]=p.split(mid,3);
                return p.step('.Ei',[p.and(wider(g,'k',nk,'b',rb,at,'t',rt,less),above)],'t');
            });
            return p.and(p.step('.Vcn',[outside],'y'),larger);
        });
    lemma('bLimOrder','消去见证，排除最大元','每个内点 x 都低于某一项。上表只用这项证明了两条与下标无关的结论。若 x 是最大元，刚得到的 t 会违反最大元的定义。',
        [good],'('+order(image)+')&~('+max(image)+')',g=>{
            const prop=p.all('x',()=>p.assume('x@'+image,inside=>{
                const info=p.to(mem(g,'x'),inside);
                return p.take(p.right(info),'k',term=>p.take(p.right(term),'b',fact=>
                    p.use('bLimLocal',g,p.left(info),p.left(term),fact)));
            }));
            const all=p.all('x',()=>p.all('y',()=>p.assume('x@'+image,inside=>
                p.spec(p.left(p.use(':.Ve,mp',prop,inside)),'y'))));
            const none=reject(max(image),(ex,no)=>p.take(ex,'x',largest=>
                p.take(p.right(p.use(':.Ve,mp',prop,p.left(largest))),'t',other=>{
                    const upper=p.mp(p.spec(p.right(largest),'t'),p.left(other));
                    return impossible(fromGe('t','x',upper),p.right(other),no);
                })));
            return p.and(all,none);
        });
    lemma('bLimForward','单调柯西列给出实数','所有内点都在 Q 中，和补集合起来恰好得到 Q。把非空、有外点、严格比较和无最大元逐项代入分割定义。',
        [good],image+'@R',g=>{
            const inside='t@'+image, complement='t@Q\\'+image;
            const sub=p.all('t',()=>p.assume(inside,at=>p.left(p.to(mem(g,'t'),at))));
            const left=p.use(':d<,<<.<>2',sub);
            const union='(Q\\'+image+')U'+image;
            const all=p.all('t',()=>{
                const split=diff(image,'t'),def=p.ax('dU','t','Q\\'+image,image);
                const f=p.assume('t@('+union+')',h=>p.either(p.to(def,h),
                    outside=>p.left(p.to(split,outside)),at=>p.use(':.Ve,mp',sub,at)));
                const b=p.assume('t@Q',rt=>p.back(def,p.cases(inside,at=>p.step('.|2',[at],complement),
                    no=>p.step('.|1',[p.back(split,p.and(rt,no))],inside))));
                return p.iff(f,b);
            });
            const cover=p.call('.ext',['t',union,'Q'],all);
            const ordered=p.use('bLimOrder',g);
            const info=p.and(p.use('bLimStart',g),p.use('bLimProper',g),cover,p.left(ordered),p.right(ordered));
            return p.back(spec('bLimReal',image),p.and(left,info));
        });

    // A cut separates each inner point from every rational outside it.
    const inner=(r,t,inside)=>p.mp(p.spec(p.use('bLimInner',r),t),inside);
    const edge=(r,a,b,at,rat,miss)=>p.mp(p.spec(p.use('.Vs',p.use('bLimEdge',r)),b,a),at,rat,miss);
    lemma('bLimInner','分割中的点都是有理数','从 r@R 取出 r<Q，以后比较分割中的点时就有了有理数条件。',
        ['r@R'],'Vt:(t@r>t@Q)',r=>p.step(':d<,<<.<>1',[p.left(data('r',r))],'t'));
    lemma('bLimEdge','外点不可能小于等于内点','分割要求内点不超过外点且两者不同。若反向不等式也成立，反对称性就会迫使两点相等。',
        ['r@R'],'Va:Vb:(a@r>b@Q>~b@r>~b<=a)',r=>{
            const compare=p.right(p.left(p.right(data('r',r))));
            return p.all('a',()=>p.all('b',()=>p.assume('a@r',a=>p.assume('b@Q',b=>p.assume('~b@r',miss=>{
                const strict=p.mp(p.spec(compare,'a','b'),a,p.back(diff('r','b'),p.and(b,miss)));
                return p.contra('b<=a',le=>[p.use('bQanti',inner(r,'a',a),b,p.left(strict),le),p.right(strict)]);
            })))));
        });
    lemma('bLimEnds','选起点和一个外点','若 r 没有内点就等于空集。若每个有理数都在 r 中，就有 r=Q。这两种情形都违反分割条件。',
        ['r@R'],'(Es:s@r)&Eo:(o@Q&~o@r)',r=>{
            const props=data('r',r),proper=p.left(p.left(p.left(p.right(props))));
            const start=p.absurd('Es:s@r',none=>{
                const missing=p.use(':.nEVn,<<.<>1',none);
                return [p.mp(spec('.={}','r'),p.step('.Vcn',[missing],'y')),p.left(proper)];
            });
            const end=p.absurd('Eo:(o@Q&~o@r)',none=>{
                const missing=p.use(':.nEVn,<<.<>1',none);
                const back=p.all('o',()=>p.assume('o@Q',q=>p.absurd('o@r',no=>[p.and(q,no),p.use('.Ve',missing)])));
                return [p.call('.=<',['r','Q'],p.and(p.left(props),p.use(':d<,<<.<>2',back))),p.right(proper)];
            });
            return p.and(start,end);
        });
    lemma('bLimNext','内点上方还有内点','若没有比 a 大的内点，每个内点都不超过 a，a 就成了最大元。',
        ['r@R','a@r'],'Et:(t@r&~t<=a)',(r,at)=>p.absurd('Et:(t@r&~t<=a)',none=>{
            const missing=p.use(':.nEVn,<<.<>1',none);
            const upper=p.all('y',()=>p.assume('y@r',pt=>ge('a','y',p.absurd('y<=a',no=>
                [p.and(pt,no),p.spec(missing,'y')]))));
            return [p.exists('x','x@r&Vy:(y@r>x>=y)','a',p.and(at,upper)),p.right(p.right(data('r',r)))];
        }));

    const origin=['r@R','s@r'];
    const cell=(n,i)=>'('+i+'@N&'+grid(n,i)+'@r&~'+grid(n,'S('+i+')')+'@r)';
    const edgePoint=(n,c)=>'('+c+'@r&Ei:('+cell(n,'i')+'&'+c+'='+grid(n,'i')+'))';
    const sample=n=>'Ec:'+edgePoint(n,'c');
    const gridQ=(ns,nn,ni)=>p.use('bQgrid',ns,nn,ni);
    const induction=(predicate,base,step)=>p.call('apn5',[predicate,'w'],base,
        p.all('x',()=>p.assume('x@N',nx=>p.assume(predicate.replace(/\bw\b/g,'x'),prev=>step(nx,prev)))));
    lemma('bLimCross','等距网格一定跨出分割','固定 n，第 i 个网格点是 s+i/(n+1)。若没有从内到外的一步，归纳可知每个网格点都在 r 内。阿基米德性却保证网格能到达外点 o 或更高处。',
        [...origin,'n@N','o@Q&~o@r'],'Ei:'+cell('n','i'),(r,s,nn,out)=>{
            const ns=inner(r,'s',s);
            return p.absurd('Ei:'+cell('n','i'),none=>{
                const missing=p.use(':.nEVn,<<.<>1',none);
                const base=p.rw(p.sym(p.use('bQgridZero',ns,nn)),s);
                const all=induction(grid('n','w')+'@r',base,(nx,at)=>
                    p.absurd(grid('n','S(x)')+'@r',miss=>[p.and(nx,at,miss),p.spec(missing,'x')]));
                const far=p.use('bQgridFar',ns,nn,p.left(out));
                const never=p.all('k',()=>p.contra('k@N&o<='+grid('n','k'),pair=>{
                    const at=p.mp(p.spec(all,'k'),p.left(pair));
                    return [p.right(pair),edge(r,grid('n','k'),'o',at,p.left(out),p.right(out))];
                }));
                return [far,p.use(':.nEVn,<<.<>2',never)];
            });
        });
    lemma('bLimSample','每种步长都给出一个内点','在跨出分割的那一步取左端点 c。它本身属于 r，而右端点已经在 r 外。',
        [...origin,'n@N'],sample('n'),(r,s,nn)=>{
            const exists=p.take(p.right(p.use('bLimEnds',r)),'o',out=>p.use('bLimCross',r,s,nn,out));
            return p.take(exists,'k',triple=>{
                const at=p.right(p.left(triple)),pt=grid('n','k');
                const witness=p.exists('i',cell('n','i')+'&'+pt+'='+grid('n','i'),'k',p.and(triple,p.refl(pt)));
                return p.exists('c',edgePoint('n','c'),pt,p.and(at,witness));
            });
        });

    // Discharge the listed hypotheses before generalizing the ordinary variables.
    function at(name,vars,terms,...facts){
        const rule=p.ax('v'.repeat(vars.length)+'>'.repeat(facts.length)+name,...vars);
        return p.mp(p.spec(rule,...terms),...facts);
    }
    const nAnti=(i,j,ni,nj,ij,ji)=>p.call('.<=s',[i,j],ni,nj,ij,ji);
    lemma('bLimSucc','严格增大至少走一步','若 j 大于 i，已有的自然数间距引理给出 1+i≤j。把 1+i 换成后继 S(i)。',
        ['i@N','j@N','~j<=i'],'S(i)<=j',(ni,nj,gt)=>{
            const next=p.trans(p.use('<<.+s',p.ax('.1@N'),ni),p.use('bBoundPlus',ni));
            return p.rw(next,p.use('bBoundGap',nj,ni,gt));
        });
    const nextLe=ni=>p.rw(p.use('bBoundPlus',ni),p.use('<<.<=+',ni,p.ax('.1@N')));
    lemma('bLimIndex','越界后不会回到分割内','若第 S(i) 个网格点已经在分割外，更大的下标 j 对应的点也不可能在分割内，因为网格点随下标递增。',
        [...origin,'n@N',cell('n','i'),cell('n','j')],'j<=i',(r,s,nn,fi,fj)=>{
            const [ni,,miss]=p.split(fi,3),nj=p.left(p.left(fj)),ns=inner(r,'s',s);
            const outer=grid('n','S(i)'),inside=grid('n','j');
            const plus=succ('i',ni);
            return p.absurd('j<=i',gt=>{
                const increase=p.use('bQgridMono',ns,nn,plus,nj,p.use('bLimSucc',ni,nj,gt));
                return [increase,edge(r,inside,outer,p.right(p.left(fj)),gridQ(ns,nn,plus),miss)];
            });
        });
    lemma('bLimOnly','同一步长的左端点唯一','把两次越界的下标互换比较，得到 i=j。于是两个左端点相等。',
        [...origin,'n@N',edgePoint('n','a'),edgePoint('n','b')],'a=b',(r,s,nn,first,last)=>
            p.take(p.right(first),'i',fi=>p.take(p.right(last),'j',fj=>{
                const ci=p.left(fi),cj=p.left(fj);
                const hi=p.use('bLimIndex',r,s,nn,ci,cj);
                const swap=p.use('.Vs',p.step('.Vcn',[p.ax('vv>>>>>bLimIndex','i','j')],'k'));
                const lo=p.mp(p.spec(swap,'i','j'),r,s,nn,cj,ci);
                const eq=nAnti('i','j',p.left(p.left(ci)),p.left(p.left(cj)),lo,hi);
                return p.trans(p.rw(eq,p.right(fi)),p.sym(p.right(fj)));
            })));
    const pick=(n,j,d)=>'('+j+'@N&'+j+'<='+n+'&'+edgePoint(j,d)+')';
    const seen=(n,c)=>'Ej:'+pick(n,'j',c);
    const bound=(n,c)=>'Vj:Vd:('+pick(n,'j','d')+'>d<='+c+')';
    const best=(n,c)=>'('+c+'@r&('+seen(n,c)+')&('+bound(n,c)+'))';
    const bestExists=n=>'Ec:'+best(n,'c');
    const choose=(n,c,j,facts)=>p.exists('j',pick(n,'j',c),j,facts);
    const top=(n,c,fact)=>p.exists('c',best(n,'c'),c,fact);
    const upper=(fact,j,d,which)=>p.mp(p.spec(p.right(fact),j,d),which);
    const atSample=(n,nn,r,s)=>at('bLimSample',['n'],[n],r,s,nn);
    const only=(n,a,b,r,s,nn,f,g)=>at('bLimOnly',['n','a','b'],[n,a,b],r,s,nn,f,g);
    const qRefl=rat=>p.use('.|i',p.use('bQtotal',rat,rat));
    lemma('bLimFirst','第一个网格的左端点就是首项','下标不超过 0 的网格只有第 0 个，因此它的左端点是这段里最大的一个。',
        [...origin,edgePoint('0','a')],best('0','a'),(r,s,first)=>{
            const witness=choose('0','a','0',p.and(zero(),nl('0',zero()),first));
            const all=p.all('j',()=>p.all('d',()=>p.assume(pick('0','j','d'),fact=>{
                const [nj,small,pt]=p.split(fact,3);
                const least=p.rw(p.call('.0+',['j'],nj),p.call('.<=+',['0','j'],zero(),nj));
                const eq=nAnti('j','0',nj,zero(),small,least);
                const same=only('0','d','a',r,s,zero(),p.rw(eq,pt),first);
                return p.rw(same,qRefl(inner(r,'d',p.left(pt))),-1);
            })));
            return p.and(p.left(first),witness,all);
        });

    const past='Vj:Vd:('+pick('S(x)','j','d')+'>(d<=a|d=b))';
    const extend=['x@N',best('x','a'),edgePoint('S(x)','b')];
    lemma('bLimPast','新增的候选只来自下一个网格','若 j≤x，前一段的最大值 a 已经控制第 j 个候选。否则由 j≤S(x) 知 j=S(x)，候选只能等于 b。',
        [...origin,...extend],past,(r,s,nx,old,fresh)=>
            p.all('j',()=>p.all('d',()=>p.assume(pick('S(x)','j','d'),fact=>{
                const [nj,small,pt]=p.split(fact,3);
                return p.cases('j<=x',yes=>p.step('.|1',[upper(old,'j','d',p.and(nj,yes,pt))],'d=b'),no=>{
                    const other=at('bLimSucc',['i'],['x'],nx,nj,no);
                    const next=succ('x',nx),same=nAnti('j','S(x)',nj,next,small,other);
                    return p.step('.|2',[only('S(x)','d','b',r,s,next,p.rw(same,pt),fresh)],'d<=a');
                });
            }))));
    lemma('bLimUpper','合并两个上界条件','若 t 同时不低于原最大值 a 和新左端点 b，任一候选 d 都满足 d≤a≤t 或 d=b≤t。',
        ['r@R','a@Q',past],'Vt:((t@Q&a<=t&b<=t)>('+bound('S(x)','t')+'))',(r,ra,all)=>
            p.all('t',()=>p.assume('t@Q&a<=t&b<=t',info=>{
                const [rt,ac,bc]=p.split(info,3);
                return p.all('j',()=>p.all('d',()=>p.assume(pick('S(x)','j','d'),fact=>{
                    const either=p.mp(p.spec(all,'j','d'),fact);
                    return p.either(either,da=>p.use('bQtrans',inner(r,'d',p.left(p.right(fact))),ra,rt,da,ac),
                        eq=>p.rw(p.sym(eq),bc,1));
                })));
            })));
    lemma('bLimAppend','比较原最大值与新候选','把原最大值 a 和新左端点 b 中较大的一个留下。它仍是某个网格的左端点，并且控制所有已出现的候选。',
        [...origin,...extend],bestExists('S(x)'),(r,s,nx,old,fresh)=>{
            const [ar,seenA]=p.split(old,3),br=p.left(fresh);
            const ra=inner(r,'a',ar),rb=inner(r,'b',br);
            const next=succ('x',nx),all=p.use('bLimPast',r,s,nx,old,fresh);
            const seenB=choose('S(x)','b','S(x)',p.and(next,nl('S(x)',next),fresh));
            const also=p.take(seenA,'j',fact=>{
                const [nj,small,pt]=p.split(fact,3);
                const le=p.use('.<=t',nj,nx,next,small,nextLe(nx));
                return p.step('.Ei',[p.and(nj,le,pt)],'j');
            });
            const both=p.use('bLimUpper',r,ra,all);
            const add=(c,cr,which,rc,ac,bc)=>{
                const bounds=p.mp(p.spec(both,c),p.and(rc,ac,bc));
                return top('S(x)',c,p.and(cr,which,bounds));
            };
            return p.either(p.use('bQtotal',ra,rb),
                ab=>add('b',br,seenB,rb,ab,qRefl(rb)),ba=>add('a',ar,also,ra,qRefl(ra),ba));
        });
    lemma('bLimBest','对网格数归纳','从第 0 个网格开始。归纳步取出前段最大值和下一网格的左端点，再应用上一表。每个有限初段都有最大值。',
        origin,'Vx:(x@N>'+bestExists('x')+')',(r,s)=>{
            const base=p.take(atSample('0',zero(),r,s),'a',first=>top('0','a',p.use('bLimFirst',r,s,first)));
            return induction(bestExists('w'),base,(nx,prev)=>{
                const next=atSample('S(x)',succ('x',nx),r,s);
                return p.take(prev,'a',old=>p.take(next,'b',fresh=>p.use('bLimAppend',r,s,nx,old,fresh)));
            });
        });
    lemma('bLimIncreasing','扩大初段不会降低最大值','下标 u 不超过 v 时，第 u 项来自的网格也出现在前 v+1 个网格里，所以第 u 项不超过第 v 项。',
        ['u@N','v@N','u<=v',best('u','a'),best('v','b')],'a<=b',(nu,nv,uv,left,right)=>
            p.take(p.right(p.left(left)),'j',fact=>{
                const [nj,small,pt]=p.split(fact,3);
                return upper(right,'j','a',p.and(nj,p.use('.<=t',nj,nu,nv,small,uv),pt));
            }));

    // Construct the graph by separation. Keep l as a name for the set while
    // proving its properties so the bound variables of the filter stay local.
    const graph='{z@NXQ|'+best('Pr1(z)','Pr2(z)')+'}';
    const named='l='+graph;
    const row=(n,t)=>'('+n+'@N&'+t+'@Q&'+best(n,t)+')';
    const entry=(def,n,t)=>p.spec(p.use('bLimRow',def),n,t);
    const read=(def,n,t,at)=>p.to(entry(def,n,t),at);
    lemma('bLimGraph','用筛选集写出数列的图像','从 N 与 Q 的直积中筛出有序对。第二坐标必须是截至第一坐标的所有网格左端点的最大值。',
        [named],'Vz:(z@l<>(z@NXQ&'+best('Pr1(z)','Pr2(z)')+'))',def=>
            p.all('z',()=>p.use('.<>t',p.use('.=r@',p.refl('z'),def),
                p.ax('d{@|}','z','NXQ',best('Pr1(z)','Pr2(z)')))));
    lemma('bLimRow','读出有序对的两个坐标','代入 (n,t) 后，两个投影分别化成 n 和 t。属于直积的条件也拆成两项，便于从图像中取出下标与值的类型。',
        [named],'Vn:Vt:((n,t)@l<>'+row('n','t')+')',def=>{
            const test=p.use('bLimGraph',def);
            return p.all('n',()=>p.all('t',()=>{
                const info=p.rw(p.snd('n','t'),p.rw(p.fst('n','t'),p.spec(test,'(n,t)')));
                const f=p.assume('(n,t)@l',pr=>{
                    const pair=p.to(info,pr);
                    return p.and(p.use('.Xe',p.left(pair)),p.right(pair));
                });
                const b=p.assume(row('n','t'),h=>{
                    const [nn,rt,pt]=p.split(h,3);
                    return p.back(info,p.and(p.use('.Xi',nn,rt),pt));
                });
                return p.iff(f,b);
            }));
        });
    lemma('bLimRise','验证图像上的单调性','先确认 l 是直积的子集。任取图像上的两对 (u,a)、(v,b)，由 u≤v 和初段最大值的单调性得到 a≤b。',
        [named],'Rising(l)',def=>{
            const sub=p.use(':d<,<<.<>2',p.use('v:<.<>1,c.&1',p.use('bLimGraph',def)));
            const both=p.all('u',()=>p.all('v',()=>p.all('a',()=>p.all('b',()=>
                p.assume('(u,a)@l&(v,b)@l&u<=v',h=>{
                    const [first,last,le]=p.split(h,3);
                    const left=read(def,'u','a',first),right=read(def,'v','b',last);
                    return p.use('bLimIncreasing',p.left(p.left(left)),p.left(p.left(right)),le,p.right(left),p.right(right));
                })))));
            return p.back(spec('dRising','l'),p.and(sub,both));
        });
    const construction=[...origin,named];
    lemma('bLimTotal','对每个自然数都取到值','给定 n，前 n+1 个左端点的最大值 c 仍在 r 内，因而 c 是有理数。以 c 见证图像中存在 (n,c)。',
        construction,'Vn:(n@N>Eq:'+value('n','q')+')',(r,s,def)=>{
            const all=p.use('bLimBest',r,s),entries=p.use('bLimRow',def);
            return p.all('n',()=>p.assume('n@N',nn=>p.take(p.mp(p.spec(all,'n'),nn),'c',best=>{
                const rc=inner(r,'c',p.left(p.left(best)));
                const pair=p.back(p.spec(entries,'n','c'),p.and(nn,rc,best));
                return p.exists('q',value('n','q'),'c',p.and(rc,pair));
            })));
        });
    lemma('bLimFunction','同一下标只对应一个有理数','若第 n 项的值既是 q 又是 t，用 n≤n 对这两种次序应用单调性，得到 q≤t 和 t≤q。',
        construction,'Vn:(n@N>'+functionAt('n')+')',(r,s,def)=>{
            const all=p.use('bLimTotal',r,s,def);
            const mono=p.right(p.to(spec('dRising','l'),p.use('bLimRise',def)));
            return p.all('n',()=>p.assume('n@N',nn=>{
                const same=p.spec(mono,'n','n'),self=nl('n',nn);
                const unique=p.all('q',()=>p.all('t',()=>p.assume(value('n','q')+'&'+value('n','t'),fact=>{
                    const q=p.left(fact),t=p.right(fact);
                    const compare=(a,b,x,y)=>p.mp(p.spec(same,a,b),p.and(p.right(x),p.right(y),self));
                    return p.use('bQanti',p.left(q),p.left(t),compare('q','t',q,t),compare('t','q',t,q));
                })));
                return p.back(p.ax('dE!','q','t',value('n','q')),p.and(p.mp(p.spec(all,'n'),nn),unique));
            }));
        });

    const end='(c+'+mesh('n')+')';
    const wall='(c@Q&'+end+'@Q&~'+end+'@r)';
    const band='Vu:Vb:((u@N&u>=n&(u,b)@l)>(b@Q&c<=b&b<='+end+'))';
    const square=mesh('n')+'*'+mesh('n')+'<=e';
    lemma('bLimWall','网格左端点加一个步长就是外点','找回左端点 c 的格号 i。第 S(i) 个网格点不在 r 中，它恰好等于 c 加上步长。',
        [...origin,'n@N',edgePoint('n','c')],wall,(r,s,nn,fact)=>{
            const ns=inner(r,'s',s),rc=inner(r,'c',p.left(fact));
            return p.take(p.right(fact),'i',w=>{
                const pair=p.left(w),ni=p.left(p.left(pair));
                const higher=gridQ(ns,nn,succ('i',ni));
                const eq=p.rw(p.sym(p.right(w)),p.use('bQgridStep',ns,nn,ni));
                return p.and(rc,p.rw(eq,higher),p.rw(eq,p.right(pair)));
            });
        });
    lemma('bLimBand','一个网格就能夹住整个尾段','从下标 n 起，初段最大值 b 都不低于第 n 个网格的左端点 c。又因 b 是内点，它不超过右端点。',
        [...construction,'n@N',edgePoint('n','c')],band,(r,s,def,nn,fact)=>{
            const bounds=p.use('bLimWall',r,s,nn,fact);
            const re=p.right(p.left(bounds)),miss=p.right(bounds),test=p.use('bLimRow',def);
            return p.all('u',()=>p.all('b',()=>p.assume('u@N&u>=n&(u,b)@l',h=>{
                const ge=p.right(p.left(h)),pr=p.right(h);
                const info=p.to(p.spec(test,'u','b'),pr),rb=p.right(p.left(info)),max=p.right(info);
                const lower=upper(max,'n','c',p.and(nn,fromGe('n','u',ge),fact));
                const strict=edge(r,'b',end,p.left(p.left(max)),re,miss);
                return p.and(rb,lower,le(rb,re,strict));
            })));
        });
    lemma('bLimMesh','选出平方不超过 e 的步长','先取不超过 e 的正倒数。它又不超过 1，两条不等式相乘就得到步长的平方不超过 e。',
        [positive],'En:(n@N&'+square+')',given=>{
            const [re,pos,nz]=p.split(given,3);
            const exists=p.use('bQarch',re,fromGe('0q','e',pos),nz);
            return p.take(exists,'n',fact=>{
                const nn=p.left(fact),[rh,h0,h1]=p.split(p.use('bQrecip',nn),3);
                const bound=p.use('bQmono',rh,rh,re,p.ax('bQone'),h0,h0,p.right(fact),h1);
                return p.step('.Ei',[p.and(nn,p.rw(p.use('bQmulOne',re),bound))],'n');
            });
        });
    lemma('bLimSquare','同一小区间中的两项满足平方误差','把第 u、v 项分别放进同一个区间。无须指定两项的大小次序，它们的差的平方至多是步长的平方。',
        ['n@N',positive,square,wall,band,indices('n')],close('e'),(nn,given,small,bounds,inside,idx)=>{
            const [nu,nv,un,vn]=p.split(idx,4);
            const [rh,h0]=p.split(p.use('bQrecip',nn),3);
            const hh=p.use('bQmul',rh,rh),rc=p.left(p.left(bounds)),re=p.left(p.left(given));
            return p.all('lu',()=>p.all('lv',()=>p.assume('(u,lu)@l',pr=>p.assume('(v,lv)@l',other=>{
                const [a,ca,au]=p.split(p.mp(p.spec(inside,'u','lu'),p.and(nu,un,pr)),3);
                const [b,cb,bu]=p.split(p.mp(p.spec(inside,'v','lv'),p.and(nv,vn,other)),3);
                const estimate=p.use('bQsqInterval',a,b,rc,rh,h0,ca,cb,au,bu);
                const delta=p.use('bQsub',a,b);
                return p.use('bQtrans',p.use('bQmul',delta,delta),hh,re,estimate,small);
            }))));
        });
    lemma('bLimTail','对尾段内的下标作全称概括','固定误差 e 和对应的网格 n。把上一表的估计用于所有不小于 n 的自然数下标，再消去所取的左端点 c。',
        [...construction,positive,'n@N',square],tail('n','e'),(r,s,def,given,nn,small)=>
            p.take(p.use('bLimSample',r,s,nn),'c',fact=>{
                const bounds=p.use('bLimWall',r,s,nn,fact),inside=p.use('bLimBand',r,s,def,nn,fact);
                return p.all('u',()=>p.all('v',()=>p.assume(indices('n'),idx=>
                    p.use('bLimSquare',nn,given,small,bounds,inside,idx))));
            }));
    lemma('bLimSequence','前段最大值构成单调柯西列','对每个正有理数 e 选出下标 n，把尾段估计和每项唯一存在的结论合在一起，按 Cauchy 的定义验算。',
        construction,good,(r,s,def)=>{
            const mono=p.use('bLimRise',def);
            const sub=p.left(p.to(spec('dRising','l'),mono));
            const all=p.all('e',()=>p.assume(positive,given=>p.take(p.use('bLimMesh',given),'n',fact=>{
                const nn=p.left(fact);
                const estimate=p.use('bLimTail',r,s,def,given,nn,p.right(fact));
                return p.step('.Ei',[p.and(nn,estimate)],'n');
            })));
            return p.and(p.back(p.mp(spec('dCauchy','l'),sub),p.and(p.use('bLimFunction',r,s,def),all)),mono);
        });

    lemma('bLimContained','数列给出的分割包含在 r 中','若 q 低于某一项 b，且 b 在 r 中，那么 q 也在 r 中。否则外点 q 不会低于内点 b。',
        ['r@R',named,good],'Vq:(q@'+image+'>q@r)',(r,def,g)=>{
            const criterion=p.use('bLimMem',g),rows=p.use('bLimRow',def);
            return p.all('q',()=>p.assume('q@'+image,inside=>{
                const info=p.to(p.use('.Ve',criterion),inside);
                return p.take(p.right(info),'k',idx=>p.take(p.right(idx),'b',fact=>{
                    const [rb,pr,below]=p.split(fact,3);
                    const data=p.to(p.spec(rows,'k','b'),pr),at=p.left(p.left(p.right(data)));
                    const less=p.to(p.use('.<>rn',p.ax('d>=','q','b')),below);
                    return p.absurd('q@r',miss=>[le(p.left(info),rb,less),edge(r,'b','q',at,p.left(info),miss)]);
                }));
            }));
        });
    lemma('bLimHigher','用内点之间的间距选网格','设内点 t 严格大于 q，步长不超过 t−q。如果左端点 c 不超过 q，右端点就不超过 t。右端点在分割外，这与 t 在分割内矛盾。',
        [...origin,'q@r','t@r','n@N',mesh('n')+'<=t-q',edgePoint('n','c')],'~c<=q',
        (r,s,q,t,nn,small,fact)=>{
            const [rc,re,miss]=p.split(p.use('bLimWall',r,s,nn,fact),3);
            const rh=p.left(p.left(p.use('bQrecip',nn)));
            return p.contra('c<=q',cq=>[
                p.use('bQshiftLe',rc,inner(r,'q',q),inner(r,'t',t),rh,cq,small),
                edge(r,'t',end,t,re,miss)
            ]);
        });
    lemma('bLimReach','第 n 项不低于第 n 个网格的左端点','选好网格 n 后，取出第 n 项 b。它是前段最大值，故 b≥c。已知 c 严格大于 q，取 b 就能见证 q 属于所得分割。',
        [...construction,good,'q@r','n@N',edgePoint('n','c'),'~c<=q'],'q@'+image,
        (r,s,def,g,q,nn,fact,less)=>{
            const rq=inner(r,'q',q),rc=inner(r,'c',p.left(fact));
            const term=p.mp(p.spec(p.use('bLimTotal',r,s,def),'n'),nn);
            return p.take(term,'b',pair=>{
                const [rb,pr]=p.split(pair,2);
                const max=p.right(read(def,'n','b',pr));
                const cb=upper(max,'n','c',p.and(nn,nl('n',nn),fact));
                const lt=p.contra('b<=q',bq=>[p.use('bQtrans',rc,rb,rq,cb,bq),less]);
                return wider(g,'n',nn,'b',rb,pr,'q',rq,lt);
            });
        });
    lemma('bLimGap','把正间距换成下标','在 q 与 t 之间的间距上应用阿基米德性。取步长不超过间距的网格 n，再取它的左端点 c。',
        [...construction,good,'q@r','t@r&~t<=q'],'q@'+image,(r,s,def,g,q,other)=>{
            const t=p.left(other),lt=p.right(other);
            const gap=p.use('bQgap',inner(r,'q',q),inner(r,'t',t),lt);
            const exists=p.use('bQarch',...p.split(gap,3));
            return p.take(exists,'n',idx=>{
                const nn=p.left(idx);
                return p.take(p.use('bLimSample',r,s,nn),'c',fact=>{
                    const strict=p.use('bLimHigher',r,s,q,t,nn,p.right(idx),fact);
                    return p.use('bLimReach',r,s,def,g,q,nn,fact,strict);
                });
            });
        });
    lemma('bLimMatch','两个分割的内点完全相同','给定 r 的任一内点 q，由无最大元条件找到更大的内点 t。上一表保证数列有一项超过 q，补齐反向包含。',
        [...construction,good],image+'=r',(r,s,def,g)=>{
            const forward=p.use('bLimContained',r,def,g);
            const next=p.ax('v>>bLimNext','a');
            const reverse=p.all('q',()=>p.assume('q@r',q=>
                p.take(p.mp(p.spec(next,'q'),r,q),'t',other=>p.use('bLimGap',r,s,def,g,q,other))));
            return p.call('.ext',['q',image,'r'],p.use('v.<>',forward,reverse));
        });
    lemma('bLimWitness','以构造出的图像为见证','取 x=l。已经分别验证 l 是柯西列、l 单调不减，且它给出的分割就是 r。',
        construction,goal,(r,s,def)=>{
            const g=p.use('bLimSequence',r,s,def);
            const equal=p.use('bLimMatch',r,s,def,g);
            return p.exists('x','Cauchy(x)&Rising(x)&Cauchy2R(x)=r','l',p.and(g,equal));
        });
    lemma('bLimReverse','从任意实数分割得到表示','先取一个内点 s，再用 s 定出整个网格族。图像由筛选式直接给出，无须为每个下标另选一个值。',
        ['r@R'],goal,r=>p.take(p.left(p.use('bLimEnds',r)),'s',s=>{
            const namedGraph=p.exists('l',named,graph,p.refl(graph));
            return p.take(namedGraph,'l',def=>p.use('bLimWitness',r,s,def));
        }));
    return p.finish('合并单调柯西列与实数分割的双向表示',
        '正向用单调性和柯西条件取得上界。反向用网格的前段最大值构造单调柯西列。两边分别作全称概括。',
        ()=>p.and(p.step('.Vcn',[p.ax('v>bLimForward','l')],'x'),p.ax('v>bLimReverse','r')));
}
