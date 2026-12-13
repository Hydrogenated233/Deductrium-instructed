const reciprocal=i=>'Q((+1,Z(('+i+'+1,0))))';
const square=(a,b)=>'('+a+'-'+b+')*('+a+'-'+b+')';
const tolerance='e@Q&e>=0q&~e=0q';
const indices=n=>'u@N&v@N&u>='+n+'&v>='+n;

export function sequences(p){
    const constant=p.q.sourceLine===2852;
    if(!constant&&p.q.sourceLine!==2853)return null;
    const prefix=constant?'bConst':'bRecip';
    const term=constant?()=>'m':reciprocal;
    const point=i=>'('+i+','+term(i)+')';
    const graph='{'+point('n')+'|n@N}';
    const inputs=constant?['m@Q']:[];
    const member=t=>p.ax('d{|@}',t,'n','N',point('n'));
    const rational=(nat,m)=>constant?m:p.left(p.left(p.use('bQrecip',nat)));
    const at=(i,q)=>'('+i+','+q+')@'+graph;
    const entry='q@Q&'+at('i','q');
    const values='Vlu:Vlv:('+at('u','lu')+'>'+at('v','lv')+'>'+square('lu','lv')+'<=e)';
    const tail=n=>'Vu:Vv:(('+indices(n)+')>'+values+')';
    const witness='n@N&'+tail('n');
    const estimate=square(term('u'),term('v'))+'<=e';

    p.lemma(prefix+'Range','图中的每一对都属于 N×Q',
        constant?'图中的点都有形式 (n,m)。第一坐标是生成这对数的自然数，第二坐标是给定的有理数 m。':
            '从图中取一点 t，按像集的定义找到生成它的 n。由 n 是自然数可知 1/(n+1) 是有理数，所以 t∈N×Q。',
        inputs,graph+'<NXQ',m=>{
            const subset=p.all('t',()=>p.assume('t@'+graph,h=>
                p.take(p.to(member('t'),h),'n',pair=>{
                    const nat=p.left(pair);
                    return p.rw(p.right(pair),p.use('.Xi',nat,rational(nat,m)),1);
                })));
            return p.back(p.ax('d<',graph,'t','NXQ'),subset);
        });
    p.lemma(prefix+'Read','从图中读出第 i 项',
        constant?'如果 (i,w) 在图中，就有某个 n 使 (n,m)=(i,w)。比较第二坐标得 m=w。':
            '若 (i,w) 由 n 生成，比较第一坐标给出 n=i。把它代入第二坐标的等式，得到 w=1/(i+1)。',
        [at('$i','$w')],term('$i')+'=$w',inside=>{
            const rename=p.ax('.{|@}cn','n','#j','N',point('n'));
            const def=p.ax('d{|@}','($i,$w)','#j','N',point('#j'));
            return p.take(p.to(def,p.rw(rename,inside,-1)),'#j',h=>{
                const eq=p.right(h),value=p.use('.()2',eq);
                return constant?value:p.rw(p.use('.()1',eq),value,1);
            });
        });
    const read=inside=>p.use(prefix+'Read',inside);
    p.lemma(prefix+'Unique','每个下标恰有一个有理数值',
        '固定 i∈N，用 i 自己作像集中的原像。于是 q 是第 i 项，当且仅当 q 等于'+(constant?' m':' 1/(i+1)')+'。这个等价式同时给出存在性和唯一性。',
        [...inputs,'i@N'],'E!q:('+entry+')',(...args)=>{
            const nat=args.at(-1),rat=rational(nat,args[0]);
            const exists=p.exists('n','n@N&'+point('n')+'='+point('i'),'i',p.and(nat,p.refl(point('i'))));
            const inside=p.back(member(point('i')),exists);
            const unique=p.all('q',()=>p.iff(
                p.assume(entry,fact=>read(p.right(fact))),
                p.assume(term('i')+'=q',eq=>p.and(p.rw(eq,rat,1),p.rw(eq,inside,1)))
            ));
            return p.back(p.ax('.E!','q','t',entry),p.exists('t','Vq:(('+entry+')<>t=q)',term('i'),unique));
        });
    p.lemma(prefix+'Function','把唯一性推广到所有自然数',
        '把任意下标 i 换成定义中使用的 n。图里生成数对的 n 有自己的约束范围。',
        inputs,'Vn:(n@N>E!q:(q@Q&'+at('n','q')+'))',(...args)=>
            p.step('.Vcn',[p.all('i',()=>p.assume('i@N',nat=>p.use(prefix+'Unique',...args,nat)))],'n'));
    p.lemma(prefix+'Values','把通项的估计用于图中任取的两点',
        '设 (u,lu)、(v,lv) 在图中。分别读出两点的第二坐标，把 lu−lv 写成第 u 项与第 v 项的差，再同时替换平方里的两个因子。',
        [estimate],values,le=>p.all('lu',()=>p.all('lv',()=>
            p.assume(at('u','lu'),first=>p.assume(at('v','lv'),second=>{
                const lhs=p.sym(read(first)),rhs=p.sym(read(second));
                const difference=p.rw(rhs,p.rw(lhs,p.refl('lu-lv'),-1),-1);
                return p.rw(p.sym(p.use('.=r*',difference,difference)),le,1);
            })))));

    if(constant){
        p.lemma('bConstIndex','从第 0 项起，任意两项之差都是零',
            '任意两项都等于 m，所以差为 0q，平方也为 0q。由 e≥0q 可知差的平方不超过 e，取 n=0 即可。',
            ['m@Q',tolerance],'En:('+witness+')',(m,eps)=>{
                const le=p.to(p.ax('d>=','e','0q'),p.right(p.left(eps)));
                const diff=p.use('bQsubSelf',m);
                const zero=p.trans(p.use('.=r*',diff,diff),p.use('bQzeroMul',p.ax('bQzero')));
                const bound=p.rw(p.sym(zero),le,1);
                const rest=p.all('u',()=>p.all('v',()=>p.step('<a1',[p.use('bConstValues',bound)],indices('0'))));
                return p.exists('n',witness,'0',p.and(p.ax('apn1'),rest));
            });
    }else{
        reciprocalBounds(p,estimate,tail,witness);
    }

    function conclude(...args){
        const subset=p.use(prefix+'Range',...args);
        const def=p.mp(p.spec(p.ax('dCauchy'),graph),subset);
        const single=p.use(prefix+'Function',...args);
        const small=p.all('e',()=>p.assume(tolerance,eps=>p.use(prefix+'Index',...args,eps)));
        return p.back(def,p.and(single,small));
    }
    if(constant){
        p.lemma('bConstCauchy','核对常值列的柯西条件',
            '图是 N×Q 的子集，因此可以使用 dCauchy。每个下标对应唯一的有理数，而且对任意正有理数 e 都找到了起始下标。',
            inputs,'Cauchy('+graph+')',conclude);
        return p.finish('对所有有理数 m 概括',
            '证明只用到了 m∈Q。把这个前提写成蕴含，再对 m 作全称概括。',()=>p.ax('v>bConstCauchy','m'));
    }
    return p.finish('证明 1/(n+1) 是柯西数列',
        '对每个正有理数 e，已经找到一个起始下标，从这项起，任意两项之差的平方不超过 e。把这个估计和逐项的存在唯一性代回 dCauchy。',
        conclude);
}

function reciprocalBounds(p,estimate,tail,witness){
    const h=reciprocal('k');
    const range=i=>reciprocal(i)+'@Q&0q<='+reciprocal(i)+'&'+reciprocal(i)+'<=0q+'+h;
    p.lemma('bRecipSmall','从 k 起，所有项都在同一个区间内',
        '把第 k 项记作 h。若 i≥k，则 i+1 的倒数不超过 h。写成 0q+h，便于使用起点为零、长度为 h 的区间。',
        ['k@N','$i@N','$i>=k'],range('$i'),(k,i,ge)=>{
            const lower=p.left(p.use('bQrecip',i));
            const le=p.to(p.ax('d>=','$i','k'),ge);
            const upper=p.use('bQrecipAnti',k,i,le);
            const rat=p.left(p.left(p.use('bQrecip',k)));
            return p.and(lower,p.rw(p.sym(p.use('bQzeroAdd',rat)),upper,-1));
        });
    p.lemma('bRecipSquare','证明区间长度的平方不超过 e',
        '取 h=1/(k+1)。由 0≤h≤1 得 h·h≤h·1=h。只要 h≤e，区间内任意两项之差的平方也就不超过 e。',
        ['k@N','e@Q',h+'<=e'],h+'*'+h+'<=e',(k,eps,small)=>{
            const [rat,positive,le]=p.split(p.use('bQrecip',k),3);
            const hh=p.use('bQmul',rat,rat);
            const mono=p.use('bQmono',rat,rat,rat,p.ax('bQone'),positive,positive,
                p.use('.|i',p.use('bQtotal',rat,rat)),le);
            const bound=p.rw(p.use('bQmulOne',rat),mono,-1);
            return p.use('bQtrans',hh,rat,eps,bound,small);
        });
    p.lemma('bRecipPair','用同一区间估计第 u 项和第 v 项的差',
        '把区间估计的左端点取为 0q，长度取为第 k 项 h。第 u 项和第 v 项都在这个区间内，所以差的平方至多为 h·h。',
        ['k@N','e@Q',h+'<=e',indices('k')],estimate,(k,eps,small,later)=>{
            const [u,v,uk,vk]=p.split(later,4);
            const [a,az,ah]=p.split(p.use('bRecipSmall',k,u,uk),3);
            const [b,bz,bh]=p.split(p.use('bRecipSmall',k,v,vk),3);
            const [rat,positive]=p.split(p.left(p.use('bQrecip',k)),2);
            const inside=p.use('bQsqInterval',a,b,p.ax('bQzero'),rat,positive,az,bz,ah,bh);
            const difference=p.use('bQsub',a,b);
            return p.use('bQtrans',p.use('bQmul',difference,difference),p.use('bQmul',rat,rat),eps,
                inside,p.use('bRecipSquare',k,eps,small));
        });
    p.lemma('bRecipTail','同一个 k 适用于所有后续项',
        '先固定 k，再任取 u、v。只要两个下标都不小于 k，通项的估计就适用于图中对应的 lu 与 lv。',
        ['k@N','e@Q',h+'<=e'],tail('k'),(...args)=>
            p.all('u',()=>p.all('v',()=>p.assume(indices('k'),later=>
                p.use('bRecipValues',p.use('bRecipPair',...args,later))))));
    p.lemma('bRecipIndex','按给定的 e 选择起始下标',
        '由 e≥0q 且 e≠0q，阿基米德性（Archimedean property）给出 k∈N，使 1/(k+1)≤e。把 k 作为定义要求的下标 n，之后就能对所有 u、v 使用同一个界。',
        [tolerance],'En:('+witness+')',eps=>{
            const [rat,ge,nz]=p.split(eps,3);
            const choose=p.use('bQarch',rat,p.to(p.ax('d>=','e','0q'),ge),nz);
            return p.take(choose,'k',fact=>{
                const k=p.left(fact);
                const later=p.use('bRecipTail',k,rat,p.right(fact));
                return p.exists('n',witness,'k',p.and(k,later));
            });
        });
}
