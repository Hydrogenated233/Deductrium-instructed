import {scale} from './distribute.mjs';
import {strictMultiplication} from './embedding-product.mjs';
import {signedProducts} from './signed.mjs';

const both=['u@R','v@R','u>=0r','v>=0r'];
const three=['u@R','v@R','w@R','u>=0r','v>=0r','w>=0r'];
const real=['$x@R','$y@R','$z@R'];
const pair=real.slice(0,2);
const all=(p,name,vars,count)=>p.ax('v'.repeat(vars.length)+'>'.repeat(count)+name,...vars);
function apply(p,rule,terms,...facts){
    for(let index=1;index<terms.length;index++)rule=p.step('v'.repeat(index)+'.Vcn',[rule],'#term'+index);
    return p.mp(p.spec(rule,...terms),...facts);
}
const inst=(p,name,vars,terms,...facts)=>apply(p,all(p,name,vars,facts.length),terms,...facts);
const product=(p,left,right,...facts)=>apply(p,p.ax('bScaleAll'),[left,right],...facts);
const read=(p,left,right,point,...facts)=>p.spec(p.right(product(p,left,right,...facts)),point);
const point=(p,set,term,fact,inside)=>p.mp(p.spec(p.ax('bRpoint'),set,term),fact,inside);
const rational=(p,set,term,fact,inside)=>p.mp(p.spec(p.ax('bRmember'),set,term),fact,inside);
const mul=(p,left,right)=>p.use('bQmul',left,right);
const same=(p,rat)=>p.use('.|i',p.use('bQtotal',rat,rat));
const weak=(p,first,second,lt)=>p.mp(p.use(':d|,<<.<>1',p.use('bQtotal',second,first)),lt);
const witness=(p,terms,...facts)=>inst(p,'bScaleWitness','uvkmn',terms,...facts);
const negative=(p,terms,...facts)=>inst(p,'bScaleNegative','uvk',terms,...facts);

function commute(p){
    p.lemma('bGroupSwapPair','交换两个非负内点',
        '由 k<mn 和有理数乘法交换律得到 k<nm。交换 m、n 后，也要交换它们所属的分割和非负条件。',
        [...both,'k@Q','m@u&n@v&0q<=m&0q<=n&~m*n<=k'],'k@(v*u)',(left,right,nn,ge,rat,data)=>{
            const [first,second,lower,upper,lt]=p.split(data,5);
            const row=rational(p,'u','m',left,first),col=rational(p,'v','n',right,second);
            const strict=p.rw(p.use('bQmulComm',row,col),lt,1);
            return witness(p,['v','u','k','n','m'],right,left,ge,nn,rat,p.and(second,first,upper,lower,strict));
        });
    p.lemma('bGroupSwap','交换因子后内点仍在乘积里',
        '若 k 为负，交换两因子后仍然收入 k。另一种情形从乘积分割中取出 m 和 n，按上一表调换顺序。',
        [...both,'k@(u*v)'],'k@(v*u)',(left,right,nn,ge,at)=>{
            const args=[left,right,nn,ge];
            const [rat,reason]=p.split(p.to(read(p,'u','v','k',...args),at),2);
            return p.either(reason,neg=>negative(p,['v','u','k'],right,left,ge,nn,rat,neg),
                exists=>p.take(exists,'m',row=>p.take(row,'n',data=>p.use('bGroupSwapPair',...args,rat,data))));
        });
    p.lemma('bGroupComm','两个非负实数相乘可以交换次序',
        '把 u 和 v 对调，同一条包含关系就给出反向包含。由外延性得到等式。',
        both,'u*v=v*u',(left,right,nn,ge)=>{
            const reverse=apply(p,all(p,'bGroupSwap','uvk',5),['v','u']);
            return p.call('.ext',['k','u*v','v*u'],p.all('k',()=>p.iff(p.use('>bGroupSwap',left,right,nn,ge),
                p.mp(p.spec(reverse,'k'),right,left,ge,nn))));
        });
    p.lemma('bRmulCommNN','代入任意两个非负实数',
        '先改名避开代入式中的自由变量，再代入两个实数及其非负条件。',
        [...pair,'$x>=0r','$y>=0r'],'$x*$y=$y*$x',(...facts)=>inst(p,'bGroupComm','uv',['$x','$y'],...facts));
}

function exactProduct(p){
    p.lemma('bGroupGrow','同时增大两个非负因子，乘积严格增大',
        '设 0≤i<a、0≤j<b。先得 ij≤ib。由于 b>0，给 i<a 同乘 b 得 ib<ab。即使 j=0，第二步也仍是严格不等式。',
        ['i@Q','j@Q','a@Q','b@Q','0q<=i','0q<=j','~a<=i','~b<=j'],
        '0q<=a&0q<=b&~a*b<=i*j',(first,second,row,col,nn,ge,lt,gt)=>{
            const zero=p.ax('bQzero'),le=weak(p,second,col,gt);
            const lower=p.use('bQtrans',zero,first,row,nn,weak(p,first,row,lt));
            const upper=p.use('bQtrans',zero,second,col,ge,le);
            const pos=p.contra('b<=0q',back=>[p.use('bQtrans',col,zero,second,back,ge),gt]);
            const init=p.use('bQmono',first,second,first,col,nn,ge,same(p,first),le);
            const strict=p.use('bQmulStrict',first,row,col,lt,pos);
            const order=p.contra('a*b<=i*j',back=>[
                p.use('bQtrans',mul(p,row,col),mul(p,first,second),mul(p,first,col),back,init),strict]);
            return p.and(lower,upper,order);
        });
    p.lemma('bGroupExact','非负内点的乘积本身也在乘积分割里',
        '要收入 ij，不能拿 i、j 直接作见证，因为定义要求严格小于。分别在原分割里取更大的内点 a、b，就有 ij<ab。',
        [...both,'i@u','j@v','0q<=i','0q<=j'],'i*j@(u*v)&0q<=i*j',(left,right,nn,ge,first,second,lower,upper)=>{
            const info=point(p,'u','i',left,first),other=point(p,'v','j',right,second);
            const row=p.left(p.left(info)),col=p.left(p.left(other)),rat=mul(p,row,col);
            const zero=p.ax('bQzero'),ref=same(p,zero);
            const sign=p.rw(p.use('bQzeroMul',zero),p.use('bQmono',zero,zero,row,col,ref,ref,lower,upper),1);
            const insert=p.spec(all(p,'bScaleWitness','uvkmn',6),'u','v','i*j');
            const at=p.take(p.right(info),'a',next=>p.take(p.right(other),'b',last=>{
                const larger=p.left(next),higher=p.left(last);
                const data=p.use('bGroupGrow',row,col,rational(p,'u','a',left,larger),rational(p,'v','b',right,higher),
                    lower,upper,p.right(next),p.right(last));
                const [apos,bpos,gt]=p.split(data,3);
                return p.mp(p.spec(insert,'a','b'),left,right,nn,ge,rat,p.and(larger,higher,apos,bpos,gt));
            }));
            return p.and(at,sign);
        });
}

const start='((u*v)*w)',rotated='((v*w)*u)';
const outer='s@(u*v)&h@w&0q<=s&0q<=h&~s*h<=k';
const inner='i@u&j@v&0q<=i&0q<=j&~i*j<=s';
const grouped=(p,left,right,first,second,nn,ge)=>{
    const facts=[first,second,nn,ge];
    return [p.left(product(p,left,right,...facts)),inst(p,'bScaleSign','uv',[left,right],...facts)];
};

function associate(p){
    p.lemma('bGroupTriple','把括号从前两个因子移到后两个因子',
        '由 k<sh、s<ij 和 h≥0 得 k<sh≤(ij)h=(jh)i。由 bGroupExact，jh 本身就是 vw 的非负内点，所以可用 jh 和 i 见证 k 属于 (vw)u。',
        [...three,'k@Q',outer,inner],'k@'+rotated,(left,middle,right,nn,ge,sign,rat,data,more)=>{
            const [at,last,lower,upper,lt]=p.split(data,5),[first,second,ipos,jpos,gt]=p.split(more,5);
            const sub=p.left(product(p,'u','v',left,middle,nn,ge));
            const bound=rational(p,'u*v','s',sub,at),tail=rational(p,'w','h',right,last);
            const row=rational(p,'u','i',left,first),col=rational(p,'v','j',middle,second);
            const both=mul(p,row,col);
            const order=p.use('bQmono',bound,tail,both,tail,lower,upper,weak(p,bound,both,gt),same(p,tail));
            const strict=p.contra('(i*j)*h<=k',back=>[
                p.use('bQtrans',mul(p,bound,tail),mul(p,both,tail),rat,order,back),lt]);
            const change=p.trans(p.use('bQmulAssoc',row,col,tail),p.use('bQmulComm',row,mul(p,col,tail)));
            const exact=inst(p,'bGroupExact','uvij',['v','w','j','h'],middle,right,ge,sign,second,last,jpos,upper);
            const [value,positive]=grouped(p,'v','w',middle,right,ge,sign);
            const entry=p.and(p.left(exact),first,p.right(exact),ipos,p.rw(change,strict,1));
            return witness(p,['v*w','u','k','j*h','i'],value,left,positive,nn,rat,entry);
        });
    p.lemma('bGroupInner','拆出内层乘积的见证',
        '外层的第一个因子 s 属于 uv，且 s≥0。因此它不可能是靠负数那一支入集的，必有 i、j 使 s<ij。',
        [...three,'k@Q',outer],'k@'+rotated,(left,middle,right,nn,ge,sign,rat,data)=>{
            const [at,,lower]=p.split(data,5);
            const info=p.to(read(p,'u','v','s',left,middle,nn,ge),at);
            return p.either(p.right(info),neg=>p.step('.m',[lower,neg],'k@'+rotated),
                exists=>p.take(exists,'i',row=>p.take(row,'j',more=>
                    p.use('bGroupTriple',left,middle,right,nn,ge,sign,rat,data,more))));
        });
    p.lemma('bGroupRotate','把第一个因子挪到最后',
        '设 k 属于 (uv)w。负有理数也在 (vw)u 里。其余情形先取 s 属于 uv、h 属于 w，使 k<sh，再拆开 s。',
        [...three,'k@'+start],'k@'+rotated,(left,middle,right,nn,ge,sign,at)=>{
            const [value,positive]=grouped(p,'u','v',left,middle,nn,ge);
            const [rat,reason]=p.split(p.to(read(p,'u*v','w','k',value,right,positive,sign),at),2);
            const [other,bound]=grouped(p,'v','w',middle,right,ge,sign);
            return p.either(reason,neg=>negative(p,['v*w','u','k'],other,left,bound,nn,rat,neg),
                exists=>p.take(exists,'s',row=>p.take(row,'h',entry=>
                    p.use('bGroupInner',left,middle,right,nn,ge,sign,rat,entry))));
        });
    p.lemma('bGroupCycle','轮换三次回到原来的乘积',
        '从 (uv)w 到 (vw)u 只需轮换一次。反过来，从 (vw)u 经 (wu)v 再到 (uv)w，便得反向包含。',
        three,start+'='+rotated,(left,middle,right,nn,ge,sign)=>{
            const rule=all(p,'bGroupRotate','uvwk',7);
            const next=apply(p,rule,['v','w','u']),last=apply(p,rule,['w','u','v']);
            const equal=p.all('k',()=>{
                const step=p.mp(p.spec(next,'k'),middle,right,left,ge,sign,nn);
                const back=p.mp(p.spec(last,'k'),right,left,middle,sign,nn,ge);
                return p.iff(p.use('>bGroupRotate',left,middle,right,nn,ge,sign),p.use('.t',step,back));
            });
            return p.call('.ext',['k',start,rotated],equal);
        });
    p.lemma('bGroupAssoc','非负实数乘法结合律',
        '轮换后得到 (vw)u。因 vw 非负，交换外层的两个因子便得到 u(vw)。',
        three,start+'=u*(v*w)',(left,middle,right,nn,ge,sign)=>{
            const [value,positive]=grouped(p,'v','w',middle,right,ge,sign);
            return p.trans(p.use('bGroupCycle',left,middle,right,nn,ge,sign),p.use('bRmulCommNN',value,left,positive,nn));
        });
    p.lemma('bRmulAssocNN','代入三个非负实数',
        '依次代入三个因子，先给出它们是实数的条件，再给出三个非负条件。',
        [...real,'$x>=0r','$y>=0r','$z>=0r'],'($x*$y)*$z=$x*($y*$z)',(...facts)=>
            inst(p,'bGroupAssoc','uvw',['$x','$y','$z'],...facts));
}

function zeroProduct(p){
    p.lemma('bGroupZeroSign','零分割非负','零分割包含在自身中，按实数序的定义即 0r≤0r。',
        [],'0r>=0r',()=>{
            const sub=p.back(p.ax('d<','0r','k','0r'),p.all('k',()=>p.ax('.i','k@0r')));
            const zero=p.ax('bRzero');
            return p.back(p.ax('d>=','0r','0r'),p.back(p.call('dR<=',['0r','0r'],zero,zero),sub));
        });
    p.lemma('bGroupZero','零乘非负实数等于零',
        '乘积分割总收入负有理数。若有一对非负内点作见证，第一个必须在零分割里，这与它非负矛盾。',
        ['u@R','u>=0r'],'0r*u=0r',(value,nn)=>{
            const facts=[p.ax('bRzero'),value,p.ax('bGroupZeroSign'),nn];
            const info=p.right(product(p,'0r','u',...facts));
            const equal=p.all('k',()=>{
                const test=p.spec(p.ax('bRzeroIn'),'k'),entry=p.spec(info,'k');
                const from=p.assume('k@(0r*u)',at=>{
                    const [rat,reason]=p.split(p.to(entry,at),2);
                    return p.either(reason,neg=>p.back(test,p.and(rat,neg)),exists=>
                        p.take(exists,'m',row=>p.take(row,'n',data=>{
                            const [first,,ge]=p.split(data,5);
                            return p.step('.m',[ge,p.right(p.to(p.spec(p.ax('bRzeroIn'),'m'),first))],'k@0r');
                        })));
                });
                const to=p.assume('k@0r',at=>negative(p,['0r','u','k'],...facts,...p.split(p.to(test,at),2)));
                return p.iff(from,to);
            });
            return p.call('.ext',['k','0r*u','0r'],equal);
        });
    p.lemma('bRzeroMulNN','把非负因子代入零乘法',
        '实数 x 非负时，取 u=x 得到 0r·x=0r。',['$x@R','$x>=0r'],'0r*$x=0r',(...facts)=>
            inst(p,'bGroupZero','u',['$x'],...facts));
}

export function nonnegativeProducts(p){
    if(p.fs.deductions.bRmulAssocNN)return;
    scale(p);
    strictMultiplication(p);
    commute(p);
    exactProduct(p);
    zeroProduct(p);
    associate(p);
}

const negate=(p,proof)=>p.use('bDiffEq',p.refl('0r'),proof);
const opposite=(p,value)=>p.use('bRsub',p.ax('bRzero'),value);
const times=(p,left,right)=>p.use('.=r*',left,right);
const leftFlip=(p,left,right)=>p.left(p.use('bRflip',left,right));
const rightFlip=(p,left,right)=>p.right(p.use('bRflip',left,right));
const signs=(p,value,yes,no)=>p.either(p.use('bRsign',value),yes,no);

function signedFactors(p){
    signedProducts(p);
    p.lemma('bGroupNegLeft','把左因子的负号移到积外',
        '把左因子取为 −x，得到 (−x)y=−((−(−x))y)。消去 x 前面的两个负号。',
        pair,'(0r-$x)*$y=0r-$x*$y',(left,right)=>
            p.trans(leftFlip(p,opposite(p,left),right),negate(p,times(p,p.use('bRdoubleNeg',left),p.refl('$y')))));
    p.lemma('bGroupNegRight','把右因子的负号移到积外',
        '给右因子 −y 再取一次相反数，得到 y。积外的负号保留。',
        pair,'$x*(0r-$y)=0r-$x*$y',(left,right)=>
            p.trans(rightFlip(p,left,opposite(p,right)),negate(p,times(p,p.refl('$x'),p.use('bRdoubleNeg',right)))));
}

function signedZero(p){
    p.lemma('bGroupOppositeZero','零的相反数仍是零',
        '把 0+0=0 代入相反数的唯一性。第二个加数是零，所以第一个加数就是零的相反数。',
        [],'0r-0r=0r',()=>{
            const zero=p.ax('bRzero');
            return p.sym(p.use('bRoppUnique',zero,zero,p.use('bRaddZero',zero)));
        });
    p.lemma('bRzeroMul','零乘任意实数等于零',
        '若 x 非负，直接用非负情形。若 −x 非负，先求 0·(−x)，再取这个积的相反数。',
        ['$x@R'],'0r*$x=0r',value=>signs(p,value,
            nn=>p.use('bRzeroMulNN',value,nn),
            ge=>p.trans(rightFlip(p,p.ax('bRzero'),value),negate(p,p.use('bRzeroMulNN',opposite(p,value),ge)),
                p.ax('bGroupOppositeZero'))));
}

function signedCommute(p){
    p.lemma('bGroupCommLeft','只要求左因子非负',
        '若 −y 非负，在 x 与 −y 之间用交换律。两边同取相反数，就把负号从等号左边的右因子移到右边的左因子。',
        [...pair,'$x>=0r'],'$x*$y=$y*$x',(left,right,nn)=>signs(p,right,
            ge=>p.use('bRmulCommNN',left,right,nn,ge),
            ge=>p.trans(rightFlip(p,left,right),negate(p,p.use('bRmulCommNN',left,opposite(p,right),nn,ge)),
                p.sym(leftFlip(p,right,left)))));
    p.lemma('bRmulComm','任意两个实数的乘法交换律',
        '若 x 非负，上一表已经允许 y 取任意符号。若 −x 非负，先交换 −x 和 y，再对等式两边取相反数。',
        pair,'$x*$y=$y*$x',(left,right)=>signs(p,left,
            nn=>p.use('bGroupCommLeft',left,right,nn),
            nn=>p.trans(leftFlip(p,left,right),negate(p,p.use('bGroupCommLeft',opposite(p,left),right,nn)),
                p.sym(rightFlip(p,right,left)))));
}

function signedAssociate(p){
    const goal='($x*$y)*$z=$x*($y*$z)';
    const product=(left,right)=>p.use('bRmul',left,right);
    const leftNeg=(first,second)=>p.use('bGroupNegLeft',first,second);
    const rightNeg=(first,second)=>p.use('bGroupNegRight',first,second);
    const change=(before,equality,after)=>p.trans(before,negate(p,equality),p.sym(after));
    const moveLeft=(first,second,third,flip)=>p.trans(
        leftFlip(p,product(first,second),third),negate(p,times(p,p.sym(flip),p.refl('$z'))));
    const moveRight=(first,second,third,flip)=>p.trans(
        rightFlip(p,first,product(second,third)),negate(p,times(p,p.refl('$x'),p.sym(flip))));
    p.lemma('bGroupAssocLast','放开第三个因子的符号',
        '设 x、y 非负。若 −z 非负，先用 (xy)(−z)=x(y(−z))。取相反数时，右边先把 y(−z) 写成 −(yz)，再用乘法定义。',
        [...real,'$x>=0r','$y>=0r'],goal,(first,second,third,nn,ge)=>signs(p,third,
            sign=>p.use('bRmulAssocNN',first,second,third,nn,ge,sign),
            sign=>change(rightFlip(p,product(first,second),third),
                p.use('bRmulAssocNN',first,second,opposite(p,third),nn,ge,sign),
                moveRight(first,second,third,rightNeg(second,third)))));
    p.lemma('bGroupAssocMiddle','放开中间因子的符号',
        '现在 z 可以任意。若 −y 非负，先证明 (x(−y))z=x((−y)z)。把 x(−y) 和 (−y)z 分别写成 −(xy) 和 −(yz)，等式两边再同取相反数。',
        [...real,'$x>=0r'],goal,(first,second,third,nn)=>signs(p,second,
            ge=>p.use('bGroupAssocLast',first,second,third,nn,ge),
            ge=>change(moveLeft(first,second,third,rightNeg(first,second)),
                p.use('bGroupAssocLast',first,opposite(p,second),third,nn,ge),
                moveRight(first,second,third,leftNeg(second,third)))));
    p.lemma('bRmulAssoc','任意三个实数的乘法结合律',
        '最后只需考虑 x 的符号。若 −x 非负，把上一表用于 −x、y、z，再用 (−x)y=−(xy) 把左边的负号移到整个积外。',
        real,goal,(first,second,third)=>signs(p,first,
            nn=>p.use('bGroupAssocMiddle',first,second,third,nn),
            nn=>change(moveLeft(first,second,third,leftNeg(first,second)),
                p.use('bGroupAssocMiddle',opposite(p,first),second,third,nn),
                leftFlip(p,first,product(second,third)))));
}

export function groupProducts(p){
    if(p.fs.deductions.bRmulAssoc)return;
    nonnegativeProducts(p);
    signedFactors(p);
    signedCommute(p);
    signedZero(p);
    signedAssociate(p);
}
