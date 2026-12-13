import {rootSquares} from './root-squares.mjs';

const root=base=>`{q@Q|(~0q<=q|q*q@${base})}`;
const cut=root('u');
const raise=set=>`Et:(t@${set}&~t<=k)`;
const down=set=>`Vw:(w@Q>w<=k>w@${set})`;
const local=set=>`Vk:(k@${set}>(k@Q&(${down(set)})&(${raise(set)})))`;
const reach='Et:(t@Q&0q<=t&~t*t<=a&t*t@u)';
const real=['u@R','0r<=u'];
const factors=(first,second,term='m')=>`${term}@${first}&n@${second}&0q<=${term}&0q<=n`;
const witness=(first,second,point)=>`Em:En:(${factors(first,second)}&~m*n<=${point})`;

function rootCuts(p){
    const zero=()=>p.ax('bQzero');
    const same=rat=>p.use('.|i',p.use('bQtotal',rat,rat));
    const mul=(first,second)=>p.use('bQmul',first,second);
    const data=fact=>p.to(p.spec(p.ax('bProdReal'),'u'),fact);
    const diff=(set,point)=>p.spec(p.ax('bProdDiff'),set,point);
    const inside=(fact,point,at)=>p.mp(p.spec(p.use('bRootInside',fact),point),at);
    const lower=(fact,first,second,...args)=>p.mp(p.spec(p.use('.Vs',p.use('bRootDown',fact)),second,first),...args);
    const member=point=>p.spec(p.ax('bRootIn'),point);
    const negative=(point,rat,neg)=>p.back(member(point),p.and(rat,p.step('.|1',[neg],`${point}*${point}@u`)));
    const admit=(point,rat,sq)=>p.back(member(point),p.and(rat,p.step('.|2',[sq],`~0q<=${point}`)));
    const nullIn=point=>p.spec(p.ax('bRootZeroIn'),point);
    const weaker=(first,second,strict,goal)=>p.either(p.use('bQtotal',first,second),yes=>yes,no=>p.step('.m',[no,strict],goal));
    const larger=(set,point,at,strict)=>p.exists('t',`t@${set}&~t<=k`,point,p.and(at,strict));
    p.lemma('bRootInside','分割的内点都是有理数',
        '从 u@R 取出 u 是 Q 的子集。以后只要知道 k 在 u 里，就能用有理数的运算法则。',
        ['u@R'],'Vk:(k@u>k@Q)',fact=>p.to(p.ax('d<','u','k','Q'),p.left(data(fact))));
    p.lemma('bRootDown','不超过内点的有理数也在分割里',
        '若 b≤a，且 a 在 u 里而 b 在外面，分割条件给出 a≤b 且 a≠b，违反反对称性。',
        ['u@R'],'Va:Vb:(a@u>b@Q>b<=a>b@u)',fact=>{
            const order=p.right(p.left(p.right(data(fact))));
            return p.all('a',()=>p.all('b',()=>p.assume('a@u',at=>p.assume('b@Q',rat=>p.assume('b<=a',le=>
                p.absurd('b@u',miss=>{
                    const strict=p.mp(p.spec(order,'a','b'),at,p.back(diff('u','b'),p.and(rat,miss)));
                    return [p.use('bQanti',inside(fact,'a',at),rat,p.left(strict),le),p.right(strict)];
                }))))));
        });
    p.lemma('bRootHigher','把内点向右移动',
        '如果没有比 a 更大的内点，所有内点 y 都满足 y≤a，a 就是最大元。',
        ['u@R','a@u'],'Et:(t@u&~t<=a)',(fact,at)=>p.absurd('Et:(t@u&~t<=a)',none=>{
            const missing=p.use(':.nEVn,<<.<>1',none);
            const all=p.all('y',()=>p.assume('y@u',pt=>p.back(p.ax('d>=','a','y'),
                p.absurd('y<=a',no=>[p.and(pt,no),p.spec(missing,'y')]))));
            return [p.exists('x','x@u&Vy:(y@u>x>=y)','a',p.and(at,all)),p.right(p.right(data(fact)))];
        }));
    p.lemma('bRootReach','在内点上方找一个仍在分割里的平方',
        '给定非负内点 a，先取更大的内点 b。找 t≥0 使 a<t²≤b。即使 t² 恰好等于 b，它也在分割里。',
        ['u@R','a@u','0q<=a'],reach,(fact,at,nn)=>{
            const first=inside(fact,'a',at);
            return p.take(p.use('bRootHigher',fact,at),'b',next=>{
                const second=inside(fact,'b',p.left(next));
                return p.take(p.use('bRootBetween',first,second,nn,p.right(next)),'t',result=>{
                    const rat=p.left(p.left(p.left(result)));
                    const sq=lower(fact,'b','t*t',p.left(next),mul(rat,rat),p.right(result));
                    return p.step('.Ei',[p.and(p.left(result),sq)],'t');
                });
            });
        });
    p.lemma('bRootTest','用向下封闭和无最大元检验分割',
        '已知 d 非空且不是整个 Q。若外点 y 不超过内点 x，向下封闭就会把 y 收进来。每个内点上方还有内点，故没有最大元。',
        ['~d={}','~d=Q',local('d')],'d@R',(nonempty,proper,all)=>{
            const info=(point,at)=>p.mp(p.spec(all,point),at);
            const sub=p.all('k',()=>p.assume('k@d',at=>p.left(p.left(info('k',at)))));
            const union='(Q\\d)Ud';
            const cover=p.all('k',()=>{
                const both=p.ax('dU','k','Q\\d','d'),outside=diff('d','k');
                const from=p.assume(`k@(${union})`,at=>p.either(p.to(both,at),
                    miss=>p.left(p.to(outside,miss)),yes=>p.mp(p.spec(sub,'k'),yes)));
                const to=p.assume('k@Q',rat=>p.back(both,p.cases('k@d',yes=>p.step('.|2',[yes],'k@Q\\d'),
                    miss=>p.step('.|1',[p.back(outside,p.and(rat,miss))],'k@d'))));
                return p.iff(from,to);
            });
            const order=p.all('x',()=>p.all('y',()=>p.assume('x@d',at=>p.assume('y@Q\\d',out=>{
                const [rat,miss]=p.split(p.to(diff('d','y'),out),2);
                const [first,below]=p.split(p.left(info('x',at)),2);
                const back=p.contra('y<=x',le=>[p.mp(p.spec(below,'y'),rat,le),miss]);
                return p.and(weaker(first,rat,back,'x<=y'),p.contra('x=y',eq=>[p.rw(eq,at,1),miss]));
            }))));
            const max='Ex:(x@d&Vy:(y@d>x>=y))';
            const none=p.contra(max,exists=>[exists,p.take(exists,'x',top=>p.take(p.right(info('x',p.left(top))),'t',next=>{
                const ge=p.mp(p.spec(p.right(top),'t'),p.left(next));
                return p.step('.m',[p.to(p.ax('d>=','x','t'),ge),p.right(next)],`~(${max})`);
            }))]);
            const clauses=p.and(nonempty,proper,p.call('.ext',['k',union,'Q'],cover),order,none);
            return p.back(p.spec(p.ax('bProdReal'),'d'),p.and(p.back(p.ax('d<','d','k','Q'),sub),clauses));
        });
    const test=(set,...facts)=>p.mp(p.spec(p.ax('v>>>bRootTest','d'),set),...facts);
    p.lemma('bRootZeroIn','实数零恰好收入负有理数',
        '定义写成 x≤0 且 x≠0。用全序和反对称性把它换成乘积分割里用的 ~0q≤x。',
        [],'Vx:(x@0r<>(x@Q&~0q<=x))',()=>p.all('x',()=>{
            const def=p.use('.<>t',p.use('.=r@',p.refl('x'),p.ax('d0r')),p.ax('d{@|}','x','Q','x<=0q&~x=0q'));
            const from=p.assume('x@0r',at=>{
                const [rat,sign]=p.split(p.to(def,at),2);
                return p.and(rat,p.contra('0q<=x',ge=>[p.use('bQanti',rat,zero(),p.left(sign),ge),p.right(sign)]));
            });
            const to=p.assume('x@Q&~0q<=x',data=>{
                const [rat,neg]=p.split(data,2);
                const ne=p.contra('x=0q',eq=>[p.rw(p.sym(eq),same(zero()),-1),neg]);
                return p.back(def,p.and(rat,p.and(weaker(rat,zero(),neg,'x<=0q'),ne)));
            });
            return p.iff(from,to);
        }));
    p.lemma('bRootZero','实数零满足分割条件',
        '负有理数给出内点，零本身留在外面。任一负有理数和零之间还有负有理数。',
        [],'0r@R',()=>{
            const start=p.take(p.ax('bQneg'),'a',neg=>p.use('.=n{}',p.back(nullIn('a'),neg)));
            const proper=p.contra('0r=Q',eq=>[same(zero()),p.right(p.to(nullIn('0q'),p.rw(p.sym(eq),zero())))]);
            const all=p.all('k',()=>p.assume('k@0r',at=>{
                const [rat,neg]=p.split(p.to(nullIn('k'),at),2);
                const below=p.all('w',()=>p.assume('w@Q',other=>p.assume('w<=k',le=>{
                    const sign=p.contra('0q<=w',ge=>[p.use('bQtrans',zero(),other,rat,ge,le),neg]);
                    return p.back(nullIn('w'),p.and(other,sign));
                })));
                const next=p.take(p.use('bQdense',rat,zero(),neg),'t',mid=>{
                    const [point,gt,lt]=p.split(mid,3);
                    return larger('0r','t',p.back(nullIn('t'),p.and(point,lt)),gt);
                });
                return p.and(rat,below,next);
            }));
            return test('0r',start,proper,all);
        });
    const negatives=set=>`Vk:(k@Q>~0q<=k>k@${set})`;
    p.lemma('bRootNonneg','把实数非负改写成内点条件',
        '按实数序的定义，0r≤u 要求零分割包含在 u 中。也就是说，每个负有理数都属于 u。',
        ['u@R'],`0r<=u<>(${negatives('u')})`,fact=>{
            const def=p.use('.<>t',p.call('dR<=',['0r','u'],p.ax('bRootZero'),fact),p.ax('d<','0r','k','u'));
            const from=p.assume('0r<=u',nn=>p.all('k',()=>p.assume('k@Q',rat=>p.assume('~0q<=k',neg=>
                p.mp(p.spec(p.to(def,nn),'k'),p.back(nullIn('k'),p.and(rat,neg)))))));
            const to=p.assume(negatives('u'),all=>p.back(def,p.all('k',()=>p.assume('k@0r',at=>
                p.mp(p.spec(all,'k'),...p.split(p.to(nullIn('k'),at),2))))));
            return p.iff(from,to);
        });
    p.lemma('bRootIn','写出候选平方根的内点条件',
        '负有理数一律收入。对非负有理数 q，只检查 q² 是否属于 u。',
        [],`Vq:(q@${cut}<>(q@Q&(~0q<=q|q*q@u)))`,()=>p.all('q',()=>p.ax('d{@|}','q','Q','~0q<=q|q*q@u')));
    const extract=(point,data,sign)=>p.either(p.right(data),neg=>p.step('.m',[sign,neg],`${point}*${point}@u`),sq=>sq);
    p.lemma('bRootPoint','非负内点的平方属于原分割',
        '已知 k≥0，排除负数那一支，留下 k 是有理数和 k² 属于 u 两个条件。',
        [],`Vk:(k@${cut}>0q<=k>(k@Q&k*k@u))`,()=>p.all('k',()=>p.assume(`k@${cut}`,at=>p.assume('0q<=k',sign=>{
            const info=p.to(member('k'),at);
            return p.and(p.left(info),extract('k',info,sign));
        }))));
    p.lemma('bRootBelow','候选平方根向下封闭',
        '设 w≤k。若 w 非负，则 k 也非负，故 w²≤k²，而 k² 已在 u 里。若 w 为负，直接收入。',
        ['u@R',`k@${cut}`],down(cut),(fact,at)=>{
            const info=p.to(member('k'),at),rat=p.left(info);
            return p.all('w',()=>p.assume('w@Q',point=>p.assume('w<=k',le=>p.cases('0q<=w',nn=>{
                const sign=p.use('bQtrans',zero(),point,rat,nn,le);
                const bound=p.use('bQmono',point,point,rat,rat,nn,nn,le,le);
                return admit('w',point,lower(fact,'k*k','w*w',extract('k',info,sign),mul(point,point),bound));
            },neg=>negative('w',point,neg)))));
        });
    p.lemma('bRootNext','候选平方根没有最大元',
        '若 k<0，在 k 与零之间取点。若 k≥0，在 u 中找比 k² 大的平方 t²。由 t≤k 会推出 t²≤k²，故 t 是更大的内点。',
        ['u@R',`k@${cut}`],raise(cut),(fact,at)=>{
            const info=p.to(member('k'),at),rat=p.left(info);
            return p.cases('0q<=k',nn=>{
                const rule=p.all('a',()=>p.use('>>bRootReach',fact));
                const sign=p.rw(p.use('bQzeroMul',zero()),p.use('bQmono',zero(),zero(),rat,rat,same(zero()),same(zero()),nn,nn),1);
                const exists=p.mp(p.spec(rule,'k*k'),extract('k',info,nn),sign);
                return p.take(exists,'t',next=>{
                    const [point,ge,strict,sq]=p.split(next,4);
                    const gt=p.contra('t<=k',le=>[p.use('bQmono',point,point,rat,rat,ge,ge,le,le),strict]);
                    return larger(cut,'t',admit('t',point,sq),gt);
                });
            },neg=>p.take(p.use('bQdense',rat,zero(),neg),'t',mid=>{
                const [point,gt,lt]=p.split(mid,3);
                return larger(cut,'t',negative('t',point,lt),gt);
            }));
        });
    p.lemma('bRootOmit','从原分割的外点得到一个上界',
        '外点 a 必非负，否则它会属于 u。若 a+2 在候选分割里，就有 (a+2)²≤a，从而 a+2≤a+1。',
        [...real,'a@Q\\u'],`~${cut}=Q`,(fact,nn,out)=>{
            const [rat,miss]=p.split(p.to(diff('u','a'),out),2);
            const all=p.to(p.use('bRootNonneg',fact),nn);
            const sign=p.absurd('0q<=a',neg=>[p.mp(p.spec(all,'a'),rat,neg),miss]);
            const [bound,le]=p.split(p.use('bQupOne',rat),2),[end,next]=p.split(p.use('bQupOne',bound),2);
            const ge=p.use('bQtrans',zero(),bound,end,p.use('bQtrans',zero(),rat,bound,sign,le),next);
            const point='((a+1q)+1q)';
            return p.contra(`${cut}=Q`,eq=>{
                const at=p.rw(p.sym(eq),end,-1);
                const sq=p.right(p.mp(p.spec(p.ax('bRootPoint'),point),at,ge));
                const order=p.right(p.left(p.right(data(fact))));
                const small=p.left(p.mp(p.spec(order,`${point}*${point}`,'a'),sq,out));
                return [p.use('bRootBound',end,rat,sign,small),p.use('bRootUnit',bound)];
            });
        });
    p.lemma('bRootCut','候选分割是非负实数',
        '负有理数保证非空，也保证所得实数非负。取 u 的一个外点排除整个 Q，再代入向下封闭与没有最大元的结论。',
        real,`${cut}@R&0r<=${cut}`,(fact,nn)=>{
            const neg=p.all('k',()=>p.assume('k@Q',rat=>p.assume('~0q<=k',lt=>negative('k',rat,lt))));
            const start=p.take(p.ax('bQneg'),'a',data=>p.use('.=n{}',p.mp(p.spec(neg,'a'),p.left(data),p.right(data))));
            const out=p.mp(p.spec(p.ax('v>bProdOut','a'),'u'),fact);
            const proper=p.take(out,'a',outside=>p.use('bRootOmit',fact,nn,outside));
            const all=p.all('k',()=>p.assume(`k@${cut}`,at=>p.and(p.left(p.to(member('k'),at)),
                p.use('bRootBelow',fact,at),p.use('bRootNext',fact,at))));
            const result=test(cut,start,proper,all);
            const order=p.mp(p.spec(p.ax('v>bRootNonneg','u'),cut),result);
            return p.and(result,p.back(order,neg));
        });
}

const productInfo=(left,right)=>`Vz:(z@(${left}*${right})<>(z@Q&(~0q<=z|${witness(left,right,'z')})))`;
const inputs=['u@R','v@R','0r<=u','0r<=v'];
const nonnegative=(p,term,le)=>p.back(p.ax('d>=',term,'0r'),le);
const product=(p,left,right,...facts)=>p.mp(p.spec(p.ax('vv>>>>bRootProduct','u','v'),left,right),...facts);
const pointIn=(p,base,point,at,nn)=>p.mp(p.spec(p.ax('vbRootPoint','u'),base,point),at,nn);
const put=(p,left,right,point,def,rat)=>({
    negative:neg=>p.back(def,p.and(rat,p.step('.|1',[neg],witness(left,right,point)))),
    positive:pair=>p.back(def,p.and(rat,p.step('.|2',[pair],`~0q<=${point}`)))
});
const makePair=(p,left,right,point,first,second,data)=>{
    const body=term=>`${factors(left,right,term)}&~${term}*n<=${point}`;
    const inner=p.exists('n',body(first),second,data);
    return p.exists('m',`En:(${body('m')})`,first,inner);
};

function products(p){
    p.lemma('bRootProduct','写出两个非负实数的乘积及其内点条件',
        '乘积分割已经验过是实数。它收入所有负有理数，所以非负。保留内点条件，稍后用它取出和填入两个因子。',
        inputs,`u*v@R&0r<=u*v&(${productInfo('u','v')})`,(first,second,nn,ge)=>{
            const def=p.mp(p.spec(p.ax('dR*1'),'u','v'),first,second,nonnegative(p,'u',nn),nonnegative(p,'v',ge));
            const fact=p.rw(p.sym(def),p.use('bProdCut',first,second),1);
            const info=p.rw(p.sym(def),p.ax('bProdIn'),1);
            const all=p.all('k',()=>p.assume('k@Q',rat=>p.assume('~0q<=k',neg=>
                put(p,'u','v','k',p.spec(info,'k'),rat).negative(neg))));
            const order=p.mp(p.spec(p.ax('v>bRootNonneg','u'),'u*v'),fact);
            return p.and(fact,p.back(order,all),info);
        });
}

function prepare(p){
    rootSquares(p);
    if(!p.fs.deductions.bRootCut)rootCuts(p);
    if(!p.fs.deductions.bRootProduct)products(p);
}

export function rootExistence(p){
    if(p.fs.deductions.bRootSquare)return;
    prepare(p);
    const square=`(${cut}*${cut})`;
    const info=productInfo(cut,cut);
    p.lemma('bRootMax','取两个因子中较大的一个',
        '若 m≤n，则 mn≤n²，而 n² 已经在 u 中。若 n≤m，就改用 m²。两种情形都能把 mn 收进 u。',
        ['u@R',factors(cut,cut)],'m*n@Q&m*n@u',(fact,both)=>{
            const [left,right,nn,ge]=p.split(both,4);
            const [first,msq]=p.split(pointIn(p,'u','m',left,nn),2);
            const [second,nsq]=p.split(pointIn(p,'u','n',right,ge),2);
            const rat=p.use('bQmul',first,second),down=p.use('bRootDown',fact);
            const same=term=>p.use('.|i',p.use('bQtotal',term,term));
            const below=(term,point,at,le,other)=>p.mp(p.spec(down,term,'m*n'),at,rat,
                p.use('bQmono',first,second,point,point,nn,ge,le,other));
            const inside=p.either(p.use('bQtotal',first,second),
                le=>below('n*n',second,nsq,le,same(second)),le=>below('m*m',first,msq,same(first),le));
            return p.and(rat,inside);
        });
    p.lemma('bRootForward','平方分割的内点都属于 u',
        '负数由 u 非负直接收入。若 z<mn，上一表给出 mn 属于 u，向下封闭便给出 z 属于 u。',
        [...real,info,`z@${square}`],'z@u',(fact,nn,all,at)=>{
            const [rat,choice]=p.split(p.to(p.spec(all,'z'),at),2);
            const neg=p.to(p.use('bRootNonneg',fact),nn);
            return p.either(choice,lt=>p.mp(p.spec(neg,'z'),rat,lt),exists=>p.take(exists,'m',row=>p.take(row,'n',data=>{
                const [limit,inside]=p.split(p.use('bRootMax',fact,p.left(data)),2);
                const order=p.either(p.use('bQtotal',rat,limit),yes=>yes,no=>p.step('.m',[no,p.right(data)],'z<=m*n'));
                return p.mp(p.spec(p.use('bRootDown',fact),'m*n','z'),inside,rat,order);
            })));
        });
    p.lemma('bRootReverse','用同一个 t 作两个因子',
        '若 z 是 u 的非负内点，在 u 中取 t²>z 且 t≥0。于是 t 属于候选平方根，取 m=n=t 就能把 z 收进平方分割。',
        ['u@R',info,'z@u'],`z@${square}`,(fact,all,at)=>{
            const rat=p.mp(p.spec(p.use('bRootInside',fact),'z'),at);
            const insert=put(p,cut,cut,'z',p.spec(all,'z'),rat);
            return p.cases('0q<=z',nn=>{
                const rule=p.all('a',()=>p.use('>>bRootReach',fact));
                return p.take(p.mp(p.spec(rule,'z'),at,nn),'t',next=>{
                    const [point,ge,gt,sq]=p.split(next,4);
                    const inside=p.back(p.spec(p.ax('bRootIn'),'t'),p.and(point,p.step('.|2',[sq],'~0q<=t')));
                    return insert.positive(makePair(p,cut,cut,'z','t','t',p.and(inside,inside,ge,ge,gt)));
                });
            },insert.negative);
        });
    p.lemma('bRootSquare','候选平方根的平方等于 u',
        '把乘积定义中的两个实数都换成候选分割。逐点合并两个方向的蕴涵，用外延公理得到集合相等。',
        real,`${cut}@R&0r<=${cut}&${square}=u`,(fact,nn)=>{
            const valid=p.use('bRootCut',fact,nn),[value,ge]=p.split(valid,2);
            const all=p.right(product(p,cut,cut,value,value,ge,ge));
            const equal=p.all('z',()=>p.iff(p.use('>bRootForward',fact,nn,all),p.use('>bRootReverse',fact,all)));
            return p.and(valid,p.call('.ext',['z',square,'u'],equal));
        });
}

export function exercise2830(p){
    rootExistence(p);
    return p.finish('给每个非负实数选出平方根',
        '用刚刚验证的分割见证 y，同时交出 y 是实数、y 非负以及 y²=x 三条结论。这里还不需要平方根符号。',()=>{
            const rule=p.ax('v>>bRootSquare','u');
            return p.all('x',()=>p.assume('x@R&0r<=x',data=>p.exists('y','y@R&0r<=y&y*y=x',root('x'),
                p.mp(p.spec(rule,'x'),p.left(data),p.right(data)))));
        });
}

const named=set=>`Vq:(q@sqrt(${set})<>(q@Q&(~0q<=q|q*q@${set})))`;
const roots=productInfo('sqrt(u)','sqrt(v)');
const original=productInfo('u','v');
const result='sqrt(u)*sqrt(v)=sqrt(u*v)';
const lifted=(set,point,base)=>`${point}@sqrt(${set})&${point}@Q&0q<=${point}&~${point}*${point}<=${base}`;

export function exercise2841(p){
    prepare(p);
    const mul=(first,second)=>p.use('bQmul',first,second);
    const assoc=(first,second,third)=>p.use('bQmulAssoc',first,second,third);
    const times=(left,right)=>p.use('.=r*',left,right);
    const positive=(first,second,nn,ge)=>{
        const zero=p.ax('bQzero'),same=p.use('.|i',p.use('bQtotal',zero,zero));
        return p.rw(p.use('bQzeroMul',zero),p.use('bQmono',zero,zero,first,second,same,same,nn,ge),1);
    };
    const namedAt=(set,...facts)=>p.mp(p.spec(p.ax('v>>bRootNamed','u'),set),...facts);
    const extract=(all,point,at,sign,goal)=>{
        const [rat,either]=p.split(p.to(p.spec(all,point),at),2);
        return [rat,p.either(either,neg=>p.step('.m',[sign,neg],goal),yes=>yes)];
    };
    p.lemma('bRootNamed','把候选分割写成平方根符号',
        '已知 u 是非负实数，定义允许把分割改写成 sqrt(u)。它仍是非负实数，内点条件中的平方仍取有理数乘法。',
        real,`sqrt(u)@R&0r<=sqrt(u)&(${named('u')})`,(fact,nn)=>{
            const def=p.call('dsqrt',['u'],fact,nonnegative(p,'u',nn));
            return p.rw(p.sym(def),p.and(p.use('bRootCut',fact,nn),p.ax('bRootIn')));
        });
    p.lemma('bRootLift','把非负内点换成更大的平方',
        '若 a 属于 u，取 t≥0 使 t²>a 且 t² 属于 u。按定义，t 就属于 sqrt(u)。',
        [...real,'a@u','0q<=a'],`Et:(${lifted('u','t','a')})`,(fact,nn,at,ge)=>{
            const all=p.right(p.use('bRootNamed',fact,nn));
            return p.take(p.use('bRootReach',fact,at,ge),'t',data=>{
                const [rat,sign,strict,sq]=p.split(data,4);
                const point=p.back(p.spec(all,'t'),p.and(rat,p.step('.|2',[sq],'~0q<=t')));
                return p.step('.Ei',[p.and(point,rat,sign,strict)],'t');
            });
        });
    p.lemma('bRootRegroup','两个有理数的乘积平方等于平方的积',
        '在 (xy)(xy) 中先把中间的 y 和 x 括起来，交换次序后再把两个 x 和两个 y 分别合并。',
        ['$x@Q','$y@Q'],'($x*$y)*($x*$y)=($x*$x)*($y*$y)',(first,second)=>{
            const swap=p.trans(assoc(first,second,first),times(p.refl('$x'),p.use('bQmulComm',second,first)),
                p.sym(assoc(first,first,second)));
            return p.trans(p.sym(assoc(mul(first,second),first,second)),times(swap,p.refl('$y')),
                assoc(mul(first,first),second,second));
        });
    const pair=factors('sqrt(u)','sqrt(v)');
    p.lemma('bRootMultiply','把两个因子分别平方',
        '设 0≤z<mn，且 m、n 是两个平方根的非负内点。由 z²<(mn)²=m²n²，可用 m²、n² 见证 z² 属于 uv。',
        [named('u'),named('v'),original,'z@Q','0q<=z',`${pair}&~m*n<=z`],
        'z*z@(u*v)',(left,right,all,rat,nn,data)=>{
            const [first,second,ge,sign,strict]=p.split(data,5);
            const [row,msq]=extract(left,'m',first,ge,'m*m@u');
            const [col,nsq]=extract(right,'n',second,sign,'n*n@v');
            const order=p.rw(p.use('bRootRegroup',row,col),p.use('bRootStrict',rat,mul(row,col),nn,strict),1);
            const fact=p.and(msq,nsq,positive(row,row,ge,ge),positive(col,col,sign,sign),order);
            const both=makePair(p,'u','v','z*z','m*m','n*n',fact);
            return put(p,'u','v','z*z',p.spec(all,'z*z'),mul(rat,rat)).positive(both);
        });
    p.lemma('bRootMulForward','两个平方根的积包含在乘积的平方根里',
        '若 z 为负，直接收入右边。否则取出见证 z<mn 的两个因子，用上一表证明 z² 属于 uv。',
        [named('u'),named('v'),original,roots,named('u*v'),'z@(sqrt(u)*sqrt(v))'],'z@sqrt(u*v)',
        (left,right,all,both,target,at)=>{
            const [rat,choice]=p.split(p.to(p.spec(both,'z'),at),2);
            const why=p.cases('0q<=z',nn=>{
                const sq=p.either(choice,neg=>p.step('.m',[nn,neg],'z*z@(u*v)'),exists=>
                    p.take(exists,'m',row=>p.take(row,'n',data=>p.use('bRootMultiply',left,right,all,rat,nn,data))));
                return p.step('.|2',[sq],'~0q<=z');
            },neg=>p.step('.|1',[neg],'z*z@(u*v)'));
            return p.back(p.spec(target,'z'),p.and(rat,why));
        });
    const basic=`${factors('u','v')}&~m*n<=z*z`;
    const wanted=witness('sqrt(u)','sqrt(v)','z');
    p.lemma('bRootCompare','由 z²<mn 推出 z<ab',
        '已知 m≤a²、n≤b²，故 mn≤a²b²=(ab)²。如果 ab≤z，两边非负，平方后就会得到 mn≤z²，与见证矛盾。',
        ['m@Q','n@Q','z@Q',basic,lifted('u','a','m'),lifted('v','b','n')],wanted,
        (first,second,rat,data,left,right)=>{
            const [row,one,nn,gt]=p.split(left,4),[col,two,ge,larger]=p.split(right,4);
            const [,,msign,nsign,strict]=p.split(data,5);
            const weak=(point,base,no,goal)=>p.either(p.use('bQtotal',point,mul(base,base)),yes=>yes,
                back=>p.step('.m',[back,no],goal));
            const upper=p.use('bQmono',first,second,mul(one,one),mul(two,two),msign,nsign,
                weak(first,one,gt,'m<=a*a'),weak(second,two,larger,'n<=b*b'));
            const bound=p.rw(p.sym(p.use('bRootRegroup',one,two)),upper,-1);
            const both=mul(one,two),sign=positive(one,two,nn,ge);
            const order=p.contra('a*b<=z',le=>{
                const last=p.use('bQmono',both,both,rat,rat,sign,sign,le,le);
                return [p.use('bQtrans',mul(first,second),mul(both,both),mul(rat,rat),bound,last),strict];
            });
            return makePair(p,'sqrt(u)','sqrt(v)','z','a','b',p.and(row,col,nn,ge,order));
        });
    p.lemma('bRootFactors','为 m 和 n 分别选取更大的平方',
        '从 u 中取 a²>m，从 v 中取 b²>n。选出的 a 和 b 分别属于两个平方根，上一表保证它们的乘积严格大于 z。',
        [...inputs,'z@Q',basic],wanted,(first,second,nn,ge,rat,data)=>{
            const [left,right,msign,nsign]=p.split(data,5);
            const inner=p.ax('v>bRootInside','u');
            const row=p.mp(p.spec(p.mp(p.spec(inner,'u'),first),'m'),left);
            const col=p.mp(p.spec(p.mp(p.spec(inner,'v'),second),'n'),right);
            const lift=p.ax('vv>>>>bRootLift','u','a');
            const one=p.mp(p.spec(lift,'u','m'),first,nn,left,msign);
            const two=p.mp(p.spec(lift,'v','n'),second,ge,right,nsign);
            return p.take(one,'a',lower=>p.take(two,'b',upper=>p.use('bRootCompare',row,col,rat,data,lower,upper)));
        });
    p.lemma('bRootMulReverse','乘积的平方根包含在两个平方根的积里',
        '若 z≥0 且 z² 属于 uv，因 z² 也非负，乘积分割只能给出 z²<mn 这一支。用刚才选出的两点见证 z 入集。',
        [...inputs,original,roots,named('u*v'),'z@sqrt(u*v)'],'z@(sqrt(u)*sqrt(v))',
        (first,second,nn,ge,all,both,target,at)=>{
            const rat=p.left(p.to(p.spec(target,'z'),at));
            const insert=put(p,'sqrt(u)','sqrt(v)','z',p.spec(both,'z'),rat);
            return p.cases('0q<=z',sign=>{
                const [,sq]=extract(target,'z',at,sign,'z*z@(u*v)');
                const [,exists]=extract(all,'z*z',sq,positive(rat,rat,sign,sign),witness('u','v','z*z'));
                return insert.positive(p.take(exists,'m',row=>p.take(row,'n',data=>
                    p.use('bRootFactors',first,second,nn,ge,rat,data))));
            },insert.negative);
        });
    p.lemma('bRootMul','用外延性比较两个分割',
        '先确认 u、v 的乘积以及两个平方根都非负，才能对它们用相应的定义。对每个有理内点 z 合并两条蕴涵。',
        inputs,result,(first,second,nn,ge)=>{
            const [left,lsign,lhs]=p.split(p.use('bRootNamed',first,nn),3);
            const [right,rsign,rhs]=p.split(namedAt('v',second,ge),3);
            const [value,sign,all]=p.split(p.use('bRootProduct',first,second,nn,ge),3);
            const both=p.right(product(p,'sqrt(u)','sqrt(v)',left,right,lsign,rsign));
            const target=p.right(namedAt('u*v',value,sign));
            const equal=p.all('z',()=>p.iff(p.use('>bRootMulForward',lhs,rhs,all,both,target),
                p.use('>bRootMulReverse',first,second,nn,ge,all,both,target)));
            return p.call('.ext',['z','sqrt(u)*sqrt(v)','sqrt(u*v)'],equal);
        });
    return p.finish('代入题面的两个非负实数',
        '把 x≥0 和 y≥0 改写成 0≤x 和 0≤y，代入刚证明的分割等式。',
        (first,second,nn,ge)=>{
            const all=p.step('v.Vcn',[p.ax('vv>>>>bRootMul','u','v')],'#v');
            return p.mp(p.spec(all,'$x','$y'),first,second,p.to(p.ax('d>=','$x','0r'),nn),p.to(p.ax('d>=','$y','0r'),ge));
        });
}
