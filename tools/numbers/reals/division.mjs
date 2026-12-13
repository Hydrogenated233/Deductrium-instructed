const outside='Q\\u';
const witness=term=>'m@'+outside+'&~m<=0q&~('+term+')*m>=1q';
const predicate=term=>'('+term+'<=0q|Em:('+witness(term)+'))';
const cut='{z@Q|'+predicate('z')+'}';
const at=term=>'('+term+')@'+cut;
const positive=['u@R','0q@u'];
const local='k@Q&(Vw:(w@Q>w<=k>'+at('w')+'))&(Et:('+at('t')+'&~t<=k))';
const inverse='r@Q&0q<=r&m*r=1q';
const zero=p=>p.ax('bQzero');
const one=p=>p.ax('bQone');
const term=fact=>fact.text.slice(0,-2);
const add=(p,left,right)=>p.use('bQadd',left,right);
const mul=(p,left,right)=>p.use('bQmul',left,right);
const swap=(p,left,right)=>p.use('bQmulComm',left,right);
const same=(p,fact)=>p.use('.|i',p.use('bQtotal',fact,fact));
const weak=(p,left,right,strict)=>p.mp(p.to(p.ax('d|',term(right)+'<='+term(left),term(left)+'<='+term(right)),
    p.use('bQtotal',right,left)),strict);
const instance=(p,name,terms,...facts)=>p.mp(p.spec(p.ax(name),...terms),...facts);
const all=(p,name,vars,count)=>p.ax('v'.repeat(vars.length)+'>'.repeat(count)+name,...vars);
const read=(p,point)=>p.spec(p.ax('bDivRead'),point);
const complement=(p,point)=>p.spec(p.ax('bRcomplement'),'u',point);
const member=(p,point,real,inside)=>instance(p,'bRmember',['u',point],real,inside);
const compare=(p,real,point,inside,out)=>{
    const data=p.to(p.spec(p.ax('bRdefinition'),'u'),real);
    return p.left(p.mp(p.spec(p.right(p.left(p.right(data))),point,'m'),inside,out));
};
const edges=(p,real)=>p.mp(p.spec(all(p,'bRedges','a',1),'u'),real);
const opposite=(p,real)=>p.use('bRsub',p.ax('bRzero'),real);
const larger=(p,real,origin)=>p.right(instance(p,'bRpoint',['u','0q'],real,origin));
const strictOne=p=>p.contra('1q<=0q',le=>{
    const signs=p.ax('bQonePos');
    return [p.use('bQanti',one(p),zero(p),le,p.left(signs)),p.right(signs)];
});

function reciprocalCut(p){
    p.lemma('bDivRead','展开正实数的倒数下集',
        '非正有理数直接入集。其余点 k 需要一个正外点 m，使 km 严格小于一。定义中的 ≥ 取反后给出这个严格不等式。',
        [],'Vk:('+at('k')+'<>(k@Q&'+predicate('k')+'))',()=>
            p.step('.Vcn',[p.ax('vd{@|}','z','z','Q',predicate('z'))],'k'));
    p.lemma('bDivBelow','正外点的倒数以下都能入集',
        '取正外点 m 和满足 mr=1 的有理数 r。若 w<r，乘以 m 得 wm<rm=1，故可用 m 作见证。',
        ['m@'+outside,'~m<=0q',inverse,'w@Q','~r<=w'],at('w'),(out,pos,data,point,below)=>{
            const [recip,,unit]=p.split(data,3),bound=p.left(p.to(complement(p,'m'),out));
            const equal=p.trans(swap(p,recip,bound),unit);
            const strict=p.rw(equal,p.use('bQmulStrict',point,recip,bound,below,pos),1);
            const small=p.back(p.use('.<>rn',p.ax('d>=','w*m','1q')),strict);
            const exists=p.step('.Ei',[p.and(out,pos,small)],'m');
            return p.back(read(p,'w'),p.and(point,p.step('.|2',[exists],'w<=0q')));
        });
    p.lemma('bDivLocal','在同一个外点下向左、向右移动',
        '若 k<r，所有 w≤k 都小于 r。在 k 与 r 之间取有理数 t，它仍用同一个外点 m 作见证，并且 t>k。',
        ['k@Q','m@'+outside,'~m<=0q',inverse,'~r<=k'],local,(point,out,pos,data,below)=>{
            const recip=p.left(p.left(data)),rule=all(p,'bDivBelow','w',5);
            const enter=(name,fact,lt)=>p.mp(p.spec(rule,name),out,pos,data,fact,lt);
            const down=p.all('w',()=>p.assume('w@Q',value=>p.assume('w<=k',le=>
                enter('w',value,p.contra('r<=w',back=>[p.use('bQtrans',recip,value,point,back,le),below])))));
            const next=p.take(p.use('bQdense',point,recip,below),'t',entry=>{
                const [value,gt,lt]=p.split(entry,3);
                return p.step('.Ei',[p.and(enter('t',value,lt),gt)],'t');
            });
            return p.and(point,down,next);
        });
    p.lemma('bDivInterior','由 km<1 找到可移动的区间',
        '取 m 的有理倒数 r。若 r≤k，乘以非负的 m 得 1=rm≤km，矛盾。故 k<r。',
        ['k@Q','m@'+outside,'~m<=0q','~1q<=k*m'],local,(point,out,pos,small)=>{
            const bound=p.left(p.to(complement(p,'m'),out));
            return p.take(p.use('bRootInverse',bound,pos),'r',data=>{
                const [recip,lower,unit]=p.split(data,3);
                const equal=p.trans(swap(p,recip,bound),unit);
                const below=p.contra('r<=k',le=>[
                    p.rw(equal,p.use('bQmono',recip,bound,point,bound,lower,weak(p,zero(p),bound,pos),le,same(p,bound)),1),small]);
                return p.use('bDivLocal',point,out,pos,data,below);
            });
        });
    p.lemma('bDivOutside','正实数的外点都是正数',
        '若外点 m≤0，因 0 已在 u 中，向下封闭会把 m 也收入 u。',
        [...positive,'m@'+outside],'~m<=0q',(real,origin,out)=>{
            const [bound,miss]=p.split(p.to(complement(p,'m'),out),2);
            const down=p.right(p.left(instance(p,'bRpoint',['u','0q'],real,origin)));
            return p.contra('m<=0q',le=>[p.mp(p.spec(down,'m'),bound,le),miss]);
        });
    p.lemma('bDivNonpositive','非正内点也能使用正外点',
        '任选一个外点 m。若 k≤0 而 1≤km，则 0<km。由于 m>0，这会迫使 k>0。这里分别处理 k=0 和 k<0。',
        [...positive,'k@Q','k<=0q','m@'+outside],local,(real,origin,point,le,out)=>{
            const bound=p.left(p.to(complement(p,'m'),out)),pos=p.use('bDivOutside',real,origin,out);
            const nonpositive=p.cases('0q<=k',lower=>{
                const equal=p.use('bQanti',point,zero(p),le,lower);
                const collapse=p.trans(p.use('.=r*',equal,p.refl('m')),p.use('bQzeroMul',bound));
                return p.rw(p.sym(collapse),same(p,zero(p)),1);
            },lt=>{
                const strict=p.rw(p.use('bQzeroMul',bound),p.use('bQmulStrict',point,zero(p),bound,lt,pos),1);
                return weak(p,mul(p,point,bound),zero(p),strict);
            });
            const small=p.contra('1q<=k*m',back=>[p.use('bQtrans',one(p),mul(p,point,bound),zero(p),back,nonpositive),strictOne(p)]);
            return p.use('bDivInterior',point,out,pos,small);
        });
    p.lemma('bDivPoint','倒数下集向下封闭且没有最大元',
        '若 k≤0，从 u 的补集中任选一个点。若定义已经给出正外点，就沿用它。',
        [...positive,at('k')],local,(real,origin,inside)=>{
            const [point,choice]=p.split(p.to(read(p,'k'),inside),2);
            return p.either(choice,le=>p.take(p.right(edges(p,real)),'m',out=>p.use('bDivNonpositive',real,origin,point,le,out)),
                exists=>p.take(exists,'m',entry=>{
                    const [out,pos,small]=p.split(entry,3);
                    return p.use('bDivInterior',point,out,pos,p.to(p.use('.<>rn',p.ax('d>=','k*m','1q')),small));
                }));
        });
    reciprocalBound(p);
}

function reciprocalBound(p){
    p.lemma('bDivLimit','两个非负内点的乘积严格小于一',
        '设 s 属于 u，k 属于倒数下集。若 k=0，乘积为零。否则见证 m 满足 s≤m，因而 sk≤mk=km<1。',
        ['u@R','s@u',at('k'),'0q<=s','0q<=k'],'~1q<=s*k',(real,inside,other,lower,bottom)=>{
            const value=member(p,'s',real,inside),[point,choice]=p.split(p.to(read(p,'k'),other),2);
            return p.either(choice,le=>{
                const eq=p.use('bQanti',point,zero(p),le,bottom);
                const collapse=p.trans(swap(p,value,point),p.use('.=r*',eq,p.refl('s')),p.use('bQzeroMul',value));
                return p.rw(p.sym(collapse),strictOne(p),-1);
            },exists=>p.take(exists,'m',entry=>{
                const [out,,small]=p.split(entry,3),bound=p.left(p.to(complement(p,'m'),out));
                const order=p.use('bQmono',value,point,bound,point,lower,bottom,compare(p,real,'s',inside,out),same(p,point));
                const less=p.to(p.use('.<>rn',p.ax('d>=','k*m','1q')),small);
                return p.contra('1q<=s*k',back=>[p.use('bQtrans',one(p),mul(p,value,point),mul(p,point,bound),back,
                    p.rw(swap(p,bound,point),order,-1)),less]);
            }));
        });
    p.lemma('bDivMiss','正内点的倒数不在候选下集内',
        '由 0 属于 u 且 u 没有最大元，可取正内点 s。若 s 的有理倒数 r 也在候选下集内，就有 sr<1，与 sr=1 矛盾。',
        ['u@R','s@u&~s<=0q'],'~'+cut+'=Q',(real,data)=>{
            const inside=p.left(data),value=member(p,'s',real,inside),pos=p.right(data);
            const rule=all(p,'bDivLimit','k',5);
            return p.take(p.use('bRootInverse',value,pos),'r',entry=>{
                const [recip,lower,unit]=p.split(entry,3);
                return p.contra(cut+'=Q',full=>{
                    const below=p.mp(p.spec(rule,'r'),real,inside,p.rw(p.sym(full),recip),weak(p,zero(p),value,pos),lower);
                    return [p.rw(p.sym(unit),same(p,one(p)),-1),below];
                });
            });
        });
    p.lemma('bDivReal','倒数下集是实数，而且含有零',
        '零满足定义的第一支。再用正内点的倒数排除整个 Q，结合每个内点的两条性质，应用分割判据。',
        positive,cut+'@R&'+at('0q'),(real,origin)=>{
            const start=p.back(read(p,'0q'),p.and(zero(p),p.step('.|1',[same(p,zero(p))],'Em:('+witness('0q')+')')));
            const proper=p.take(larger(p,real,origin),'s',entry=>p.use('bDivMiss',real,entry));
            const points=p.all('k',()=>p.use('>bDivPoint',real,origin));
            return p.and(instance(p,'bRtest',[cut],p.use('.=n{}',start),proper,points),start);
        });
    p.lemma('bDivSign','含有零的分割非负',
        '由向下封闭性，每个负有理数都属于该分割。因此零分割包含于它，按实数次序定义得到非负性。',
        positive,'u>=0r',(real,origin)=>{
            const down=p.right(p.left(instance(p,'bRpoint',['u','0q'],real,origin)));
            const sub=p.all('k',()=>p.assume('k@0r',inside=>{
                const [point,lt]=p.split(p.to(p.spec(p.ax('bRzeroIn'),'k'),inside),2);
                return p.mp(p.spec(down,'k'),point,weak(p,point,zero(p),lt));
            }));
            const le=p.back(p.call('dR<=',['0r','u'],p.ax('bRzero'),real),p.back(p.ax('d<','0r','k','u'),sub));
            return p.back(p.ax('d>=','u','0r'),le);
        });
}

const near='Es:Em:(s@u&m@'+outside+'&~s<=k*m)';
const start='a@u&~a<=0q';
const range=['k@Q','0q<=k','~1q<=k'];
const splitSum='s@u&b@(0r-u)&k*a-a=s+b';
const splitDiff='i@0r&m@'+outside+'&b=i-m';

function approach(p){
    const shift=(left,right,common,le)=>p.to(p.use('bQaddShift',left,right,common),le);
    const plus=(left,right)=>p.use('.=r+',left,right);
    const comm=(left,right)=>p.use('bQaddComm',left,right);
    const assoc=(left,middle,right)=>p.use('bQaddAssoc',left,middle,right);
    p.lemma('bDivMargin','把固定的误差从 a 移到外点 m',
        '设 0≤k<1，a≤m。写 h=m−a，则 kh≤h。于是 km=ka+kh≤ka+h=m+(ka−a)。',
        ['a@Q','m@Q',...range,'a<=m'],'k*m<=m+(k*a-a)',(base,bound,point,lower,small,order)=>{
            const gap=p.use('bQsub',bound,base),restore=p.use('bQrestore',bound,base);
            const identity=p.trans(comm(base,zero(p)),p.use('bQzeroAdd',base));
            const nonnegative=p.back(p.use('bQaddShift',zero(p),gap,base),
                p.back(p.use('bZleCong',identity,restore),order));
            const scaled=p.use('bQmono',point,gap,one(p),gap,lower,nonnegative,weak(p,point,one(p),small),same(p,gap));
            const unit=p.trans(swap(p,one(p),gap),p.use('bQmulOne',gap));
            const product=mul(p,point,base),error=p.use('bQsub',product,base);
            const le=shift(mul(p,point,gap),gap,product,p.rw(unit,scaled,-1));
            const left=p.trans(p.sym(p.use('bQdist',point,base,gap)),p.use('.=r*',p.refl('k'),restore));
            const right=p.trans(plus(p.sym(p.use('bQrestore',product,base)),p.refl('m-a')),
                assoc(base,error,gap),plus(p.refl('a'),comm(error,gap)),p.sym(assoc(base,gap,error)),plus(restore,p.refl('k*a-a')));
            return p.to(p.use('bZleCong',left,right),le);
        });
    p.lemma('bDivAcross','由内外点的间距得到 km<s',
        '若 ka−a=s+(i−m)，两边加 m 得 m+(ka−a)=s+i。因 i<0，右边严格小于 s，而左边至少是 km。',
        ['u@R',start,...range,splitSum,splitDiff],near,(real,initial,point,lower,small,sum,diff)=>{
            const [inside,other,eq]=p.split(sum,3),[negative,out,delta]=p.split(diff,3);
            const value=member(p,'s',real,inside),base=member(p,'a',real,p.left(initial));
            const bound=p.left(p.to(complement(p,'m'),out)),change=instance(p,'bRmember',['0r-u','b'],opposite(p,real),other);
            const [offset,lt]=p.split(p.to(p.spec(p.ax('bRzeroIn'),'i'),negative),2);
            const le=p.use('bDivMargin',base,bound,point,lower,small,compare(p,real,'a',p.left(initial),out));
            const inner=p.trans(plus(p.refl('m'),delta),p.use('bQrestore',offset,bound));
            const equal=p.trans(plus(p.refl('m'),eq),p.sym(assoc(bound,value,change)),plus(comm(bound,value),p.refl('b')),
                assoc(value,bound,change),plus(p.refl('s'),inner));
            const strict=p.to(p.use('.<>rn',p.use('bQaddShift',zero(p),offset,value)),lt);
            const rightZero=p.trans(comm(value,zero(p)),p.use('bQzeroAdd',value));
            const below=p.contra('s<=k*m',back=>[
                p.use('bQtrans',value,mul(p,point,bound),add(p,value,offset),back,p.rw(equal,le,-1)),p.rw(rightZero,strict,1)]);
            return p.step('.Ei',[p.step('.Ei',[p.and(inside,out,below)],'m')],'s');
        });
    p.lemma('bDivDifference','从相反数中取出外点',
        '和式中的 b 属于 0r−u。按差的定义，b=i−m，其中 i 是负有理数，m 是 u 的外点。',
        ['u@R',start,...range,splitSum],near,(real,initial,point,lower,small,sum)=>{
            const def=instance(p,'bRsubIn',['0r','u','b'],p.ax('bRzero'),real);
            const pair=p.right(p.to(def,p.right(p.left(sum))));
            return p.take(pair,'i',entry=>p.take(entry,'m',diff=>p.use('bDivAcross',real,initial,point,lower,small,sum,diff)));
        });
    p.lemma('bDivApproach','选一对足够接近的内外点',
        '固定正内点 a。因 k<1，ka−a 是负有理数，故属于零分割。把零分割写成 u+(0r−u)，就能取出间距足够小的一对内外点。',
        ['u@R',start,...range],near,(real,initial,point,lower,small)=>{
            const base=member(p,'a',real,p.left(initial));
            const scaled=p.use('bQmulStrict',point,one(p),base,small,p.right(initial));
            const unit=p.trans(swap(p,one(p),base),p.use('bQmulOne',base));
            const product=mul(p,point,base),error=p.use('bQsub',product,base);
            const lt=p.back(p.use('.<>rn',p.use('bQsubShift',base,product,base)),p.rw(unit,scaled,1));
            const negative=p.back(p.spec(p.ax('bRzeroIn'),'k*a-a'),p.and(error,p.rw(p.use('bQsubSelf',base),lt,1)));
            const def=instance(p,'bRaddIn',['u','0r-u','k*a-a'],real,opposite(p,real));
            const pair=p.right(p.to(def,p.rw(p.sym(p.use('bRaddNeg',real)),negative,-1)));
            return p.take(pair,'s',entry=>p.take(entry,'b',sum=>p.use('bDivDifference',real,initial,point,lower,small,sum)));
        });
}

const pair=(left,right,point)=>left+'@u&'+at(right)+'&0q<='+left+'&0q<='+right+'&~'+left+'*'+right+'<='+point;
const factors=point=>'Em:En:('+pair('m','n',point)+')';
const inProduct='k@(u*'+cut+')';

function product(p){
    p.lemma('bDivProductIn','读出乘积下集的条件',
        'u 和倒数下集都含有零，因此都非负。乘积收入所有负有理数，以及严格小于某对非负内点乘积的有理数。',
        positive,'('+inProduct+'<>(k@Q&(~0q<=k|'+factors('k')+')))',(real,origin)=>{
            const data=p.use('bDivReal',real,origin);
            const sign=p.mp(p.spec(all(p,'bDivSign','u',2),cut),p.left(data),p.right(data));
            const result=instance(p,'bScaleAll',['u',cut],real,p.left(data),p.use('bDivSign',real,origin),sign);
            return p.spec(p.right(result),'k');
        });
    p.lemma('bDivOneIn','实数一的下集',
        '实数一收入所有严格小于 1q 的有理数。把定义中的筛选变量 x 换成开射线所用的 a。',
        [],'Vk:(k@1r<>(k@Q&~1q<=k))',()=>{
            const ray=p.trans(p.ax('dR1'),p.ax('.{@|}cn','x','a','Q','x<=1q&~x=1q'));
            return p.all('k',()=>p.use('.<>t',p.use('.=r@',p.refl('k'),ray),instance(p,'bRayIn',['1q','k'],one(p))));
        });
    p.lemma('bDivUpper','乘积中的点都严格小于一',
        '负数当然小于一。若给出内点 m 和 n，则 k<mn，且已证 mn<1。',
        [...positive,inProduct],'k@1r',(real,origin,inside)=>{
            const [point,choice]=p.split(p.to(p.use('bDivProductIn',real,origin),inside),2);
            const rule=all(p,'bDivLimit','sk',5);
            const below=p.either(choice,lt=>p.contra('1q<=k',back=>[
                p.use('bQtrans',zero(p),one(p),point,p.left(p.ax('bQonePos')),back),lt]),
                exists=>p.take(exists,'m',outer=>p.take(outer,'n',entry=>{
                    const [left,right,lower,bottom,strict]=p.split(entry,5);
                    const limit=p.mp(p.spec(rule,'m','n'),real,left,right,lower,bottom);
                    const first=member(p,'m',real,left),second=p.left(p.to(read(p,'n'),right));
                    const value=mul(p,first,second);
                    return p.contra('1q<=k',back=>[p.use('bQtrans',value,one(p),point,weak(p,value,one(p),limit),back),strict]);
                })));
            return p.back(p.spec(p.ax('bDivOneIn'),'k'),p.and(point,below));
        });
    const bounds='s@u&m@'+outside+'&~s<=k*m';
    p.lemma('bDivShrink','把外点的倒数略微缩小',
        '设 r 是 m 的倒数。由 km<s 得 k=(km)r<sr。r 本身未必在倒数下集中，故取 0≤t<r 且 k<ts，再用 m 证明 t 入集。',
        [...positive,'k@Q','0q<=k',bounds,inverse],inProduct,(real,origin,point,lower,data,unit)=>{
            const [inside,out,strict]=p.split(data,3),[recip,nonnegative,equal]=p.split(unit,3);
            const value=member(p,'s',real,inside),bound=p.left(p.to(complement(p,'m'),out));
            const pos=p.use('bDivOutside',real,origin,out),bottom=weak(p,zero(p),bound,pos);
            const positiveRecip=p.contra('r<=0q',le=>{
                const collapse=p.use('bQanti',recip,zero(p),le,nonnegative);
                const impossible=p.trans(p.sym(equal),swap(p,bound,recip),p.use('.=r*',collapse,p.refl('m')),p.use('bQzeroMul',bound));
                return [impossible,p.right(p.ax('bQonePos'))];
            });
            const step=p.use('bQmulStrict',mul(p,point,bound),value,recip,strict,positiveRecip);
            const gap=p.rw(swap(p,value,recip),p.rw(p.use('bRootUndo',point,bound,recip,equal),step,-1),1);
            const floor=p.rw(p.use('bQzeroMul',zero(p)),p.use('bQmono',zero(p),zero(p),point,bound,
                same(p,zero(p)),same(p,zero(p)),lower,bottom),1);
            const base=p.use('bQtrans',zero(p),mul(p,point,bound),value,floor,weak(p,mul(p,point,bound),value,strict));
            const shrink=p.mp(p.spec(all(p,'bEmbShrink','uvk',1),'r','s','k'),p.and(recip,value,point,nonnegative,base,lower,gap));
            const enter=all(p,'bDivBelow','w',5),test=p.use('bDivProductIn',real,origin);
            return p.take(shrink,'t',entry=>{
                const [other,order,less,greater]=p.split(entry,4);
                const hit=p.mp(p.spec(enter,'t'),out,pos,unit,other,less);
                const facts=p.and(inside,hit,base,order,p.rw(swap(p,other,value),greater,1));
                const inner=p.exists('n',pair('s','n','k'),'t',facts);
                const both=p.exists('m','En:('+pair('m','n','k')+')','s',inner);
                return p.back(test,p.and(point,p.step('.|2',[both],'~0q<=k')));
            });
        });
    p.lemma('bDivReach','给外点选有理倒数',
        '外点 m 严格大于零，所以有非负有理倒数。选定这个倒数后，就能用上表找出乘积见证。',
        [...positive,'k@Q','0q<=k',bounds],inProduct,(real,origin,point,lower,data)=>{
            const out=p.right(p.left(data)),bound=p.left(p.to(complement(p,'m'),out));
            const pos=p.use('bDivOutside',real,origin,out);
            return p.take(p.use('bRootInverse',bound,pos),'r',entry=>p.use('bDivShrink',real,origin,point,lower,data,entry));
        });
    p.lemma('bDivLower','一以下的每个有理数都在乘积中',
        '负数直接入集。若 0≤k<1，取正内点 a，再选 s、m 使 km<s。由 m 的倒数可以找到乘积所需的第二个内点。',
        [...positive,'k@1r'],inProduct,(real,origin,inside)=>{
            const [point,small]=p.split(p.to(p.spec(p.ax('bDivOneIn'),'k'),inside),2);
            const test=p.use('bDivProductIn',real,origin);
            return p.cases('0q<=k',lower=>{
                const close=p.take(larger(p,real,origin),'a',initial=>p.use('bDivApproach',real,initial,point,lower,small));
                return p.take(close,'s',first=>p.take(first,'m',data=>p.use('bDivReach',real,origin,point,lower,data)));
            },negative=>p.back(test,p.and(point,p.step('.|1',[negative],factors('k')))));
        });
    p.lemma('bDivUnit','倒数下集确实给出乘法逆元',
        '双向包含已经逐点证明。由外延性，u 与倒数下集的乘积等于 1r。',
        positive,'u*'+cut+'=1r',(real,origin)=>p.call('.ext',['k','u*'+cut,'1r'],
            p.all('k',()=>p.iff(p.use('>bDivUpper',real,origin),p.use('>bDivLower',real,origin)))));
}

function signs(p){
    p.lemma('bDivNoOrigin','不含零的分割包含于零分割',
        '若 u 不含零，则 u 中不能有非负数。否则沿着该内点向下就会到达零。',
        ['u@R','~0q@u'],'u<0r',(real,miss)=>{
            const sub=p.all('k',()=>p.assume('k@u',inside=>{
                const data=instance(p,'bRpoint',['u','k'],real,inside);
                const [point,down]=p.split(p.left(data),2);
                const lt=p.contra('0q<=k',le=>[p.mp(p.spec(down,'0q'),zero(p),le),miss]);
                return p.back(p.spec(p.ax('bRzeroIn'),'k'),p.and(point,lt));
            }));
            return p.back(p.ax('d<','u','k','0r'),sub);
        });
    p.lemma('bDivFlip','负分母的相反数含有零',
        '若负有理数 k 不在 u 中，就能在差 0r−u 中用 k−k 见证零。若找不到这样的 k，则零分割包含于 u。结合反向包含会得到 u=0r。',
        ['u@R','~u=0r','~0q@u'],'0q@(0r-u)',(real,nonzero,miss)=>{
            const forward=p.use('bDivNoOrigin',real,miss);
            return p.absurd('0q@(0r-u)',none=>{
                const sub=p.all('k',()=>p.assume('k@0r',negative=>p.absurd('k@u',out=>{
                    const point=p.left(p.to(p.spec(p.ax('bRzeroIn'),'k'),negative));
                    const outer=p.back(complement(p,'k'),p.and(point,out));
                    const entry=instance(p,'bRsubPairAll',['0r','u','k','k'],p.ax('bRzero'),real,negative,outer);
                    return [p.rw(p.use('bQsubSelf',point),entry,1),none];
                })));
                const reverse=p.back(p.ax('d<','0r','k','u'),sub);
                return [p.call('.=<',['u','0r'],p.and(forward,reverse)),nonzero];
            });
        });
    p.lemma('bDivNotZero','含零的分割不是实数零',
        '零分割只收入负有理数。若它也含有 0q，便会否定 0q≤0q。',
        ['0q@$u'],'~$u=0r',origin=>p.contra('$u=0r',eq=>[
            same(p,zero(p)),p.right(p.to(p.spec(p.ax('bRzeroIn'),'0q'),p.rw(eq,origin,-1)))]));
    p.lemma('bDivBoth','两个因子同时变号，乘积不变',
        '先对 (−u)(−z) 的左因子用乘法变号公式。消去 −(−u) 后，所得的 −(u(−z)) 恰好等于 uz。',
        ['u@R','z@R'],'(0r-u)*(0r-z)=u*z',(real,factor)=>{
            const changed=instance(p,'dR*2',['0r-u','0r-z'],opposite(p,real),opposite(p,factor));
            const original=instance(p,'dR*2',['u','z'],real,factor);
            return p.trans(p.rw(p.use('bRdoubleNeg',real),p.left(changed)),p.sym(p.right(original)));
        });
}

function multiplicationByOne(p){
    if(p.fs.deductions.bRmulOne)return;
    const nonnegative=['u@R','u>=0r'];
    const oneReal=()=>p.left(p.ax('bDivOneReal'));
    const test=(real,sign)=>{
        const unit=p.ax('bDivOneReal');
        const data=instance(p,'bScaleAll',['u','1r'],real,p.left(unit),sign,p.right(unit));
        return p.spec(p.right(data),'k');
    };
    p.lemma('bDivOneReal','实数一为正',
        '由有理数一的开射线得到 1r 是实数。再用 0q<1q 验证零在其中。',
        [],'1r@R&1r>=0r',()=>{
            const ray=p.trans(p.ax('dR1'),p.ax('.{@|}cn','x','a','Q','x<=1q&~x=1q'));
            const real=p.rw(p.sym(ray),instance(p,'bRayAll',['1q'],one(p)));
            const origin=p.back(p.spec(p.ax('bDivOneIn'),'0q'),p.and(zero(p),strictOne(p)));
            return p.and(real,p.mp(p.spec(all(p,'bDivSign','u',2),'1r'),real,origin));
        });
    p.lemma('bDivOneUpper','非负实数乘一不会增加内点',
        '若 k<mn，且 m、n 是两边的非负内点，则 n<1 给出 mn≤m。由 m 属于 u 可知 k 也属于 u。负有理数本就在 u 中。',
        [...nonnegative,'k@(u*1r)'],'k@u',(real,sign,inside)=>{
            const [point,choice]=p.split(p.to(test(real,sign),inside),2);
            return p.either(choice,negative=>instance(p,'bRnegativeIn',['u','k'],real,sign,point,negative),
                exists=>p.take(exists,'m',outer=>p.take(outer,'n',entry=>{
                    const [left,right,lower,bottom,strict]=p.split(entry,5);
                    const info=instance(p,'bRpoint',['u','m'],real,left);
                    const [value,down]=p.split(p.left(info),2);
                    const [other,lt]=p.split(p.to(p.spec(p.ax('bDivOneIn'),'n'),right),2);
                    const le=p.use('bQmono',value,other,value,one(p),lower,bottom,same(p,value),weak(p,other,one(p),lt));
                    const prod=mul(p,value,other);
                    const bound=p.use('bQtrans',point,prod,value,weak(p,point,prod,strict),p.rw(p.use('bQmulOne',value),le,-1));
                    return p.mp(p.spec(down,'k'),point,bound);
                })));
        });
    p.lemma('bDivOnePair','将一稍微缩小，乘积仍然够大',
        '若 0≤k<m，则 k<1·m。选 t 使 0≤t<1 且 k<tm。于是 m 和 t 是 u·1 的一对乘积见证。',
        [...nonnegative,'k@Q','0q<=k','m@u&~m<=k'],'k@(u*1r)',(real,sign,point,lower,data)=>{
            const inside=p.left(data),lt=p.right(data),value=member(p,'m',real,inside);
            const bottom=p.use('bQtrans',zero(p),point,value,lower,weak(p,point,value,lt));
            const unit=p.trans(swap(p,one(p),value),p.use('bQmulOne',value));
            const facts=p.and(one(p),value,point,p.left(p.ax('bQonePos')),bottom,lower,p.rw(p.sym(unit),lt,1));
            const shrink=p.mp(p.spec(all(p,'bEmbShrink','uvk',1),'1q','m','k'),facts);
            const rule=all(p,'bScaleWitness','uvkmn',6),oneData=p.ax('bDivOneReal');
            return p.take(shrink,'t',entry=>{
                const [other,order,less,greater]=p.split(entry,4);
                const hit=p.back(p.spec(p.ax('bDivOneIn'),'t'),p.and(other,less));
                const pair=p.and(inside,hit,bottom,order,p.rw(swap(p,other,value),greater,1));
                return p.mp(p.spec(rule,'u','1r','k','m','t'),real,p.left(oneData),sign,p.right(oneData),point,pair);
            });
        });
    p.lemma('bDivOneLower','非负实数乘一不会丢失内点',
        '负有理数可直接收入乘积。若 k 非负，取比 k 大的内点 m，用上一表构造乘积见证。',
        [...nonnegative,'k@u'],'k@(u*1r)',(real,sign,inside)=>{
            const info=instance(p,'bRpoint',['u','k'],real,inside),point=p.left(p.left(info));
            const unit=p.ax('bDivOneReal'),rule=all(p,'bScaleNegative','uvk',6);
            return p.cases('0q<=k',lower=>p.take(p.right(info),'m',entry=>p.use('bDivOnePair',real,sign,point,lower,entry)),
                negative=>p.mp(p.spec(rule,'u','1r','k'),real,p.left(unit),sign,p.right(unit),point,negative));
        });
    p.lemma('bDivOneNN','非负实数乘一不变',
        '两个分割的成员条件对每个 k 都等价，故 u·1 和 u 相等。',
        nonnegative,'u*1r=u',(real,sign)=>p.call('.ext',['k','u*1r','u'],
            p.all('k',()=>p.iff(p.use('>bDivOneUpper',real,sign),p.use('>bDivOneLower',real,sign)))));
    p.lemma('bDivOneSigned','去掉非负条件',
        '若 −u 非负，先算 (−u)·1=−u，再用 u·1=−((−u)·1) 和两次变号还原 u。',
        ['u@R'],'u*1r=u',real=>{
            const rule=all(p,'bDivOneNN','u',2);
            const flip=p.left(instance(p,'dR*2',['u','1r'],real,oneReal()));
            return p.either(p.use('bRsign',real),sign=>p.use('bDivOneNN',real,sign),sign=>{
                const equal=p.mp(p.spec(rule,'0r-u'),opposite(p,real),sign);
                return p.trans(p.rw(equal,flip),p.use('bRdoubleNeg',real));
            });
        });
    p.lemma('bRmulOne','任意实数乘一不变','概括 u 后代入实数 x，可直接用于复合表达式。',
        ['$x@R'],'$x*1r=$x',real=>p.mp(p.spec(all(p,'bDivOneSigned','u',1),'$x'),real));
}

const solveInputs=['x@R','u@R','z@R','~u=0r','u*z=1r'];

function solve(p){
    p.lemma('bDivUnique','乘法逆元唯一',
        '若 uv=uz=1，则 v=v(uz)=(vu)z=1·z=z。这里没有使用实数除法。',
        ['$u@R','$v@R','$z@R','$u*$v=1r','$u*$z=1r'],'$v=$z',(real,left,right,first,second)=>{
            const flipped=p.trans(p.use('bRmulComm',left,real),first);
            return p.trans(p.sym(p.use('bRmulOne',left)),p.use('.=r*',p.refl('$v'),p.sym(second)),
                p.sym(p.use('bRmulAssoc',left,real,right)),p.use('bRmulComm',p.use('bRmul',left,real),right),
                p.use('.=r*',p.refl('$z'),flipped),p.use('bRmulOne',right));
        });
    p.lemma('bDivPositive','正分母的商等于乘以逆元',
        '分母 u 含有 0q，故可展开正分母除法。定义中的下集与给定的 z 都是 u 的逆元，由唯一性可相互替换。',
        ['x@R','u@R','z@R','0q@u','u*z=1r'],'x/u=x*z',(numerator,real,factor,origin,unit)=>{
            const reciprocal=p.left(p.use('bDivReal',real,origin));
            const equal=p.use('bDivUnique',real,reciprocal,factor,p.use('bDivUnit',real,origin),unit);
            const def=instance(p,'dR/1',['u','x'],real,numerator,origin);
            return p.trans(def,p.use('.=r*',p.refl('x'),equal));
        });
    p.lemma('bDivNegative','把负分母换成正分母',
        '令 v=−u。由 v 含有 0q 得 v≠0r，才能在 dR/2 中取分母参数 v。此时 x/u=x/(−v)=−(x/v)。又因 v(−z)=1，右边就是 −(x(−z))=xz。',
        [...solveInputs,'~0q@u'],'x/u=x*z',(numerator,real,factor,nonzero,unit,miss)=>{
            const neg=opposite(p,real),other=opposite(p,factor),origin=p.use('bDivFlip',real,nonzero,miss);
            const valid=p.use('bDivNotZero',origin);
            const def=instance(p,'dR/2',['x','0r-u'],numerator,neg,valid);
            const equal=p.trans(p.use('bDivBoth',real,factor),unit);
            const solve=p.mp(p.spec(all(p,'bDivPositive','xuz',5),'x','0r-u','0r-z'),numerator,neg,other,origin,equal);
            const changed=p.rw(solve,p.rw(p.use('bRdoubleNeg',real),def,1));
            return p.trans(changed,p.sym(p.right(instance(p,'dR*2',['x','z'],numerator,factor))));
        });
    p.lemma('bDivCases','按分母是否含有零分类',
        '若 0q 属于 u，直接使用正分母公式。否则结合 u≠0r，改用相反数作正分母。',
        solveInputs,'x/u=x*z',(numerator,real,factor,nonzero,unit)=>p.cases('0q@u',
            origin=>p.use('bDivPositive',numerator,real,factor,origin,unit),
            miss=>p.use('bDivNegative',numerator,real,factor,nonzero,unit,miss)));
    p.lemma('bRdivSolve','用乘积等式计算实数商',
        '给定非零实数 y 和满足 yz=1 的实数 z，即可把 x/y 写成 xz。概括三个参数后再代入，允许 z 本身是复合式。',
        ['$x@R','$y@R','$z@R','~$y=0r','$y*$z=1r'],'$x/$y=$x*$z',(...facts)=>{
            const rule=p.step('v.Vcn',[all(p,'bDivCases','xuz',5)],'#u');
            const fresh=p.step('vv.Vcn',[rule],'#z');
            return p.mp(p.spec(fresh,'$x','$y','$z'),...facts);
        });
}

export function division(p){
    if(p.fs.deductions.bRdivSolve)return;
    reciprocalCut(p);
    approach(p);
    product(p);
    signs(p);
    multiplicationByOne(p);
    solve(p);
}
