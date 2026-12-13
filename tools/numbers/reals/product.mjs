const factors = 'm@u&n@v&0q<=m&0q<=n';
const pair = point => `Em:En:(${factors}&~m*n<=${point})`;
const predicate = point => `(~0q<=${point}|${pair(point)})`;
const cut = `{z@Q|${predicate('z')}}`;
const real = ['u@R','v@R'];
const interval = bound => `Vw:(w@Q>~${bound}<=w>w@${cut})`;
const ray = `Er:(r@Q&~r<=z&${interval('r')})`;

export function product(p) {
    const diff = (set,point) => p.spec(p.ax('bProdDiff'),set,point);
    const member = point => p.spec(p.ax('bProdIn'),point);
    const subset = (set,sub) => p.to(p.ax('d<',set,'k','Q'),sub);
    const data = (set,fact) => p.to(p.spec(p.ax('bProdReal'),set),fact);
    const rational = (set,clauses,point,inside) => p.mp(p.spec(subset(set,p.left(clauses)),point),inside);
    p.lemma('bProdDiff','写出补集中的点满足的条件',
        '属于 Q\\a 的点必须是有理数，而且不属于 a。把差集展开为筛选集，后面就能分别取出这两个条件。',
        [],'Va:Vk:(k@Q\\a<>(k@Q&~k@a))',()=>p.all('a',()=>p.all('k',()=>{
            const def=p.use('.=r@',p.refl('k'),p.ax('d\\','Q','k','a'));
            return p.use('.<>t',def,p.ax('d{@|}','k','Q','~k@a'));
        })));
    const order='Vx:Vy:(x@a>y@Q\\a>(x<=y&~x=y))';
    const max='Ex:(x@a&Vy:(y@a>x>=y))';
    p.lemma('bProdReal','展开实数的五条分割条件',
        '先从幂集条件取出 a 是 Q 的子集，再展开分割定义。最后要沿着等价式反向验题。',
        [],`Va:(a@R<>(a<Q&(~a={}&~a=Q&(Q\\a)Ua=Q&(${order})&~(${max}))))`,()=>p.all('a',()=>{
            const def=p.use('.=r@',p.refl('a'),p.ax('dR'));
            const filter=p.ax('d{@|}','a','Pow(Q)','DdkCut(a)');
            return p.use('.<>t',p.use('.<>t',def,filter),p.use('.<>r&',p.ax('dPow','a','Q'),p.spec(p.ax('ddkCut'),'a')));
        }));
    p.lemma('bProdOut','每个分割都漏掉某个有理数',
        '若没有这样的点，Q 的每个元素都在 a 中。结合 a 是 Q 的子集，就会得到 a=Q。',
        ['a@R'],'Ek:k@Q\\a',fact=>{
            const clauses=data('a',fact),sub=p.left(clauses);
            const proper=p.right(p.left(p.left(p.left(p.right(clauses)))));
            return p.absurd('Ek:k@Q\\a',none=>{
                const misses=p.to(p.ax('.nEVn','k','k@Q\\a'),none);
                const all=p.all('k',()=>p.assume('k@Q',inside=>p.absurd('k@a',outside=>[
                    p.back(diff('a','k'),p.and(inside,outside)),p.spec(misses,'k')
                ])));
                const reverse=p.back(p.ax('d<','Q','k','a'),all);
                return [p.call('.=<',['a','Q'],p.and(sub,reverse)),proper];
            });
        });
    p.lemma('bProdIn','读出乘积分割的两种入集理由',
        '有理数 z 可以低于零，也可以低于一对非负内点的乘积。两种情形都要求严格低于相应的界。',
        [],`Vz:(z@${cut}<>(z@Q&${predicate('z')}))`,()=>p.all('z',()=>p.ax('d{@|}','z','Q',predicate('z'))));
    const negative = (point,rat,below) => p.back(member(point),p.and(rat,p.step('.|1',[below],pair(point))));
    const makeRay = (bound,rat,below,whole) => p.exists('r',`r@Q&~r<=z&${interval('r')}`,bound,p.and(rat,below,whole));
    p.lemma('bProdZero','把零以下的有理数全部收入分割',
        '即使找不到非负的内点，负有理数也都满足左边的条件。因此至少有一个元素。',
        [],`(${interval('0q')})&~${cut}={}`,()=>{
            const whole=p.all('w',()=>p.assume('w@Q',rat=>p.assume('~0q<=w',below=>negative('w',rat,below))));
            const nonempty=p.take(p.ax('bQneg'),'a',fact=>p.use('.=n{}',p.mp(p.spec(whole,'a'),p.left(fact),p.right(fact))));
            return p.and(whole,nonempty);
        });
    p.lemma('bProdPair','固定一对因子，收入乘积以下的有理数',
        '已知 z 低于 m*n。换成任何低于 m*n 的有理数 w，仍可用原来的 m 和 n 作见证。',
        [...real,`${factors}&~m*n<=z`],ray,(first,second,fact)=>{
            const both=p.left(fact),points=p.left(p.left(both));
            const bound=p.use('bQmul',rational('u',data('u',first),'m',p.left(points)),rational('v',data('v',second),'n',p.right(points)));
            const whole=p.all('w',()=>p.assume('w@Q',rat=>p.assume('~m*n<=w',below=>{
                const inner=p.step('.Ei',[p.and(both,below)],'n');
                const outer=p.step('.Ei',[inner],'m');
                return p.back(member('w'),p.and(rat,p.step('.|2',[outer],'~0q<=w')));
            })));
            return makeRay('m*n',bound,p.right(fact),whole);
        });
    p.lemma('bProdRay','每个内点都在某条开射线上',
        '若 z 低于零，取 r=0q；否则取见证给出的 r=m*n。两种情形下，所有低于 r 的有理数都属于分割。',
        [...real,`z@${cut}`],`z@Q&(${ray})`,(first,second,inside)=>{
            const info=p.to(member('z'),inside);
            const witness=p.either(p.right(info),below=>makeRay('0q',p.ax('bQzero'),below,p.left(p.ax('bProdZero'))),
                exists=>p.take(exists,'m',inner=>p.take(inner,'n',fact=>p.use('bProdPair',first,second,fact))));
            return p.and(p.left(info),witness);
        });
    const compare=`Vw:(w@Q\\${cut}>(z<=w&~z=w))`;
    const higher=`Et:(t@${cut}&~t<=z)`;
    p.lemma('bProdPoint','用同一个界比较外点并找到更大的内点',
        '外点 w 不可能低于 r，所以 r≤w。若 w≤z，就有 r≤z，与取界条件冲突。再在 z 和 r 之间取 t，它仍在分割里。',
        ['z@Q',`r@Q&~r<=z&${interval('r')}`],`(${compare})&(${higher})`,(rat,fact)=>{
            const [bound,below,whole]=p.split(fact,3);
            const strict=p.all('w',()=>p.assume(`w@Q\\${cut}`,outside=>{
                const info=p.to(diff(cut,'w'),outside),other=p.left(info);
                const le=p.absurd('r<=w',less=>[p.mp(p.spec(whole,'w'),other,less),p.right(info)]);
                const reverse=p.contra('w<=z',back=>[p.use('bQtrans',bound,other,rat,le,back),below]);
                const forward=p.mp(p.to(p.ax('d|','w<=z','z<=w'),p.use('bQtotal',other,rat)),reverse);
                const distinct=p.contra('z=w',same=>[p.rw(p.sym(same),le),below]);
                return p.and(forward,distinct);
            }));
            const larger=p.take(p.use('bQdense',rat,bound,below),'t',mid=>{
                const [other,above,less]=p.split(mid,3);
                return p.step('.Ei',[p.and(p.mp(p.spec(whole,'t'),other,less),above)],'t');
            });
            return p.and(strict,larger);
        });
    p.lemma('bProdLocal','消去因点而异的界',
        '比较外点和找到更大内点这两条结论都不再提 r，所以只需要知道这样的 r 存在。',
        [...real,`z@${cut}`],`(${compare})&(${higher})`,(...facts)=>{
            const info=p.use('bProdRay',...facts);
            return p.take(p.right(info),'r',witness=>p.use('bProdPoint',p.left(info),witness));
        });
    const missing=`~${cut}=Q`;
    const outer=['a@Q\\u','b@Q\\v'];
    const comparePair = (clauses,point,edge,inside,outside) => {
        const relation=p.right(p.left(p.right(clauses)));
        return p.left(p.mp(p.spec(relation,point,edge),inside,outside));
    };
    p.lemma('bProdBound','用两个外点的乘积控制所有见证',
        'a 在 u 外，b 在 v 外，所以 m≤a 且 n≤b。只有见证 m、n 都非负，才能从这两项比较推出 m*n≤a*b。',
        [...real,...outer,factors],'(m*n)@Q&m*n<=a*b',(first,second,left,right,both)=>{
            const [inner,other,nonneg,otherNonneg]=p.split(both,4);
            const firstCut=data('u',first),secondCut=data('v',second);
            const leftRat=rational('u',firstCut,'m',inner),rightRat=rational('v',secondCut,'n',other);
            const le=p.use('bQmono',leftRat,rightRat,
                p.left(p.to(diff('u','a'),left)),p.left(p.to(diff('v','b'),right)),nonneg,otherNonneg,
                comparePair(firstCut,'m','a',inner,left),comparePair(secondCut,'n','b',other,right));
            return p.and(p.use('bQmul',leftRat,rightRat),le);
        });
    p.lemma('bProdOmit','任何同时不小于零和外点乘积的有理数都不在分割中',
        '若分割等于 Q，取这样的 z 就必须给出一对见证。可它们满足 m*n≤a*b≤z，与严格不等式矛盾。',
        [...real,...outer,'(a*b)@Q','z@Q','0q<=z','a*b<=z'],missing,(first,second,left,right,bound,rat,nonneg,le)=>{
            const impossible=p.all('m',()=>p.all('n',()=>p.contra(`${factors}&~m*n<=z`,fact=>{
                const info=p.use('bProdBound',first,second,left,right,p.left(fact));
                return [p.use('bQtrans',p.left(info),bound,rat,p.right(info),le),p.right(fact)];
            })));
            const equivalence=p.ax('.nVVn','m','n',`${factors}&~m*n<=z`);
            const denied=p.back(p.use('.<>rn',equivalence),p.use('<.ni',impossible));
            return p.contra(`${cut}=Q`,equal=>{
                const info=p.to(member('z'),p.rw(p.sym(equal),rat));
                return [p.right(info),p.use('.|n',p.use('<.ni',nonneg),denied)];
            });
        });
    p.lemma('bProdUpper','取零与外点乘积中较大的一个',
        '外点的乘积未必是我们想用的非负上界。若它小于零，就直接用零，这也涵盖没有非负内点的情形。',
        [...real,...outer],missing,(first,second,left,right)=>{
            const zero=p.ax('bQzero');
            const bound=p.use('bQmul',p.left(p.to(diff('u','a'),left)),p.left(p.to(diff('v','b'),right)));
            const reflexive=rat=>p.use('.|i',p.use('bQtotal',rat,rat));
            const omit=p.all('z',()=>p.use('>>>bProdOmit',first,second,left,right,bound));
            return p.either(p.use('bQtotal',zero,bound),
                le=>p.mp(p.spec(omit,'a*b'),bound,le,reflexive(bound)),
                le=>p.mp(p.spec(omit,'0q'),zero,reflexive(zero),le));
        });
    p.lemma('bProdProper','分别从两个分割之外选点',
        '先对 u 再对 v 使用外点存在性。只要各取一个外点，就能排除乘积分割等于 Q。',
        real,missing,(first,second)=>{
            const outside=p.ax('v>bProdOut','a');
            return p.take(p.mp(p.spec(outside,'u'),first),'a',left=>
                p.take(p.mp(p.spec(outside,'v'),second),'b',right=>p.use('bProdUpper',first,second,left,right)));
        });
    const union=`(Q\\${cut})U${cut}`;
    p.lemma('bProdCover','分割与补集恰好覆盖有理数集',
        '筛选集只收入有理数。反过来，对任一有理数 k，若它不在筛选集中，它就在补集中。',
        [],`(${cut}<Q)&(${union}=Q)`,()=>{
            const all=p.all('k',()=>p.assume(`k@${cut}`,inside=>p.left(p.to(member('k'),inside))));
            const sub=p.back(p.ax('d<',cut,'k','Q'),all);
            const same=p.all('k',()=>{
                const complement=diff(cut,'k');
                const def=p.ax('dU','k',`Q\\${cut}`,cut);
                const forward=p.assume(`k@(${union})`,inside=>p.either(p.to(def,inside),
                    outside=>p.left(p.to(complement,outside)),point=>p.mp(p.spec(all,'k'),point)));
                const reverse=p.assume('k@Q',rat=>p.back(def,p.cases(`k@${cut}`,
                    point=>p.step('.|2',[point],`k@Q\\${cut}`),
                    outside=>p.step('.|1',[p.back(complement,p.and(rat,outside))],`k@${cut}`))));
                return p.iff(forward,reverse);
            });
            return p.and(sub,p.call('.ext',['k',union,'Q'],same));
        });
    const strict=`Vx:Vy:(x@${cut}>y@Q\\${cut}>(x<=y&~x=y))`;
    const greatest=`Ex:(x@${cut}&Vy:(y@${cut}>x>=y))`;
    p.lemma('bProdOrder','外点严格较大，内点没有最大元',
        '把逐点结论中的 z 换成 x。若 x 是最大元，所有内点都应满足 t≤x，可稠密性给出的内点 t 却满足 t>x。',
        real,`(${strict})&~(${greatest})`,(first,second)=>{
            const local=p.all('z',()=>p.use('>bProdLocal',first,second));
            const at=inside=>p.mp(p.spec(local,'x'),inside);
            const orderAll=p.all('x',()=>p.all('y',()=>p.assume(`x@${cut}`,inside=>p.spec(p.left(at(inside)),'y'))));
            const noMax=p.contra(greatest,exists=>{
                const never=p.take(exists,'x',fact=>p.take(p.right(at(p.left(fact))),'t',larger=>{
                    const ge=p.mp(p.spec(p.right(fact),'t'),p.left(larger));
                    return p.step('.m',[p.to(p.ax('d>=','x','t'),ge),p.right(larger)],`~(${greatest})`);
                }));
                return [exists,never];
            });
            return p.and(orderAll,noMax);
        });
    p.lemma('bProdCut','把五条分割条件合在一起',
        '零以下的有理数保证非空，外点给出的上界保证分割不等于 Q。再把覆盖、严格分离和没有最大元填回实数定义。',
        real,`${cut}@R`,(first,second)=>{
            const cover=p.ax('bProdCover'),local=p.use('bProdOrder',first,second);
            const clauses=p.and(p.right(p.ax('bProdZero')),p.use('bProdProper',first,second),p.right(cover),p.left(local),p.right(local));
            return p.back(p.spec(p.ax('bProdReal'),cut),p.and(p.left(cover),clauses));
        });
    if(p.q.sourceLine!==2836)return;
    return p.finish('代回题设的两个实数',
        '用 u、v 作参数是为了避开分割定义中的约束变量 x、y。筛选条件已要求两个因子非负，因此仅验证所得集合是分割时，不必再用两个实数非负的前提。',
        (first,second)=>p.mp(p.spec(p.ax('vv>>bProdCut','u','v'),'x','y'),first,second));
}
