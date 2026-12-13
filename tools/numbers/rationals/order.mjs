import {denom,domain,den,makeDen} from './fractions.mjs';

const fraction=(num,base)=>'Q(('+num+','+base+'))';
const positive=base=>'('+base+'@'+denom+'&~'+base+'<=+0)';
const rep=(num,base,value)=>'('+num+'@Z&'+positive(base)+'&'+fraction(num,base)+'='+value+')';
const numerators=['$a','$c','$e','$g'],bases=['$b','$d','$f','$h'];
const values=['$x','$y','$z','$w'];
const reps=values.map((value,index)=>rep(numerators[index],bases[index],value));
const integers=['$a@Z','$b@Z','$c@Z','$d@Z'];
const rationals=values.map(value=>value+'@Q');
const le=(proof,left,right)=>proof.use('bZleCong',left,right);

function withReps(p,facts,fn){
    const image=p.trans(p.ax('dQ'),p.ax('.{|@}cn','x','#t',domain,'Q(x)'));
    const witnesses=facts.map((fact,index)=>{
        const term=values[index];
        const inside=p.to(p.use('.=r@',p.refl(term),image),fact);
        return p.to(p.ax('d{|@}',term,'#t',domain,'Q(#t)'),inside);
    });
    function take(...entries){
        const index=entries.length;
        if(index===facts.length)return fn(...entries);
        return p.take(witnesses[index],['#t','#s','#r','#k'][index],entry=>take(...entries,p.use('bOrdRep',entry)));
    }
    return take();
}

function coordinates(p,entry,base){
    const [num,positiveDen,eq]=p.split(entry,3);
    const valid=p.left(positiveDen);
    return {num,positiveDen,valid,eq,base:p.left(p.to(p.spec(p.ax('bDen'),base),valid))};
}

export function order(p){
    const times=(left,right)=>p.use('.=r*',left,right);
    const congruent=(left,right)=>le(p,left,right);
    const nonnegative=(integer,strict)=>p.use('bOrdNonneg',integer,strict);
    const zero=()=>p.ax('.+0@Z');
    const one=()=>p.ax('.+1@Z');
    p.lemma('bOrdNonneg','正整数也非负',
        '整数 a 与零总能比较。已知 a≤0 不成立，只剩 0≤a。',
        ['$a@Z','~$a<=+0'],'+0<=$a',(integer,strict)=>
            p.mp(p.to(p.ax('d|','$a<=+0','+0<=$a'),p.use('bZtotal',integer,zero())),strict));
    p.lemma('bOrdNZ','正整数可以作分母',
        '若 a 等于零，把 0≤0 左端的零换成 a，就与 a>0 矛盾。',
        ['$a@Z','~$a<=+0'],positive('$a'),(integer,strict)=>{
            const reflexive=p.use('.|i',p.use('bZtotal',zero(),zero()));
            const nz=p.contra('$a=+0',eq=>[p.back(congruent(eq,p.refl('+0')),reflexive),strict]);
            return p.and(makeDen(p,integer,nz),strict);
        });
    p.lemma('bOrdUnit','整数一是正分母',
        '整数一能作分母，故不为零。它的平方严格为正，又有 1·1=1。',
        [],positive('+1'),()=>{
            const valid=p.ax('bDenOne'),[,nz]=den(p,'+1',valid);
            const square=p.use('bZpos',one(),nz);
            const strict=p.to(p.use('.<>rn',congruent(p.use('bZoneMul',one()),p.refl('+0'))),square);
            return p.and(valid,strict);
        });
    p.lemma('bOrdBaseMul','正分母的积仍是正分母',
        '从 0≤b 和 0≤d 得到 0·0≤bd。两个分母的积不为零，所以反向不等式不能成立。',
        [positive('$b'),positive('$d')],positive('$b*$d'),(left,right)=>{
            const db=p.left(left),dd=p.left(right);
            const [first]=den(p,'$b',db),[second]=den(p,'$d',dd);
            const valid=p.use('bDenMul',db,dd);
            const [integer,nz]=den(p,'$b*$d',valid);
            const reflexive=p.use('.|i',p.use('bZtotal',zero(),zero()));
            const compare=p.use('bZmono',zero(),zero(),first,second,reflexive,reflexive,
                nonnegative(first,p.right(left)),nonnegative(second,p.right(right)));
            const forward=p.rw(p.use('bZzeroMul',zero()),compare,1);
            const strict=p.contra('$b*$d<=+0',back=>[p.use('bZanti',integer,zero(),back,forward),nz]);
            return p.and(valid,strict);
        });
    p.lemma('bOrdSquare','把分母换成正平方',
        '分子和分母同时乘原分母 b。两分数相等只需验证 a(bb)=b(ab)，且 b 不为零保证 bb>0。',
        ['$a@Z','$b@'+denom],rep('($a*$b)','($b*$b)',fraction('$a','$b')),(num,base)=>{
            const [integer,nz]=den(p,'$b',base);
            const top=p.use('bZmul',num,integer),bottom=p.use('bDenMul',base,base);
            const equality=p.use('bQeq',num,base,top,bottom);
            const cross=p.trans(p.sym(p.use('bZassoc',num,integer,integer)),
                times(p.use('bZcomm',num,integer),p.refl('$b')),p.use('bZassoc',integer,num,integer));
            return p.and(top,p.and(bottom,p.use('bZpos',integer,nz)),p.sym(p.back(equality,cross)));
        });
    p.lemma('bOrdRep','把像集中的原像换成正分母代表',
        '由 Q 的定义取出数对 t，展开两个投影。用上一表把分母换成平方，再把等式右端写回原来的有理数 x。',
        ['$t@'+domain+'&Q($t)=$x'],rep('(Pr1($t)*Pr2($t))','(Pr2($t)*Pr2($t))','$x'),entry=>{
            const pair=p.to(p.ax('.X','$t','Z',denom),p.left(entry)),fields=p.right(pair);
            const equal=p.trans(p.sym(p.rw(p.left(pair),p.refl('Q($t)'),-1)),p.right(entry));
            const normalized=p.use('bOrdSquare',p.left(fields),p.right(fields));
            return p.and(p.left(normalized),p.trans(p.right(normalized),equal));
        });
    const multiply=(left,right)=>p.use('bZmul',left,right);
    const swap=(left,right)=>p.use('bZcomm',left,right);
    const compare=(left,right)=>p.use('bOrdCompare',left,right);
    p.lemma('bOrdCompare','用正分母作交叉比较',
        '设 x=a/b，y=c/d。先验证 bd 非负，才可用有理数序的定义。右端把 bc 写成 cb，方便与反向不等式对照。',
        reps.slice(0,2),'($x<=$y<>$a*$d<=$c*$b)',(first,second)=>{
            const left=coordinates(p,first,'$b'),right=coordinates(p,second,'$d');
            const product=p.use('bOrdBaseMul',left.positiveDen,right.positiveDen);
            const sign=nonnegative(multiply(left.base,right.base),p.right(product));
            const bottom=times(p.snd('$a','$b'),p.snd('$c','$d'));
            const order=p.back(congruent(p.refl('+0'),bottom),sign);
            const ge=p.back(p.ax('d>=','Pr2(($a,$b))*Pr2(($c,$d))','+0'),order);
            const def=p.use('<<<dQ<=',p.use('.Xi',left.num,left.valid),p.use('.Xi',right.num,right.valid),ge);
            const ad=times(p.fst('$a','$b'),p.snd('$c','$d'));
            const cb=p.trans(times(p.snd('$a','$b'),p.fst('$c','$d')),swap(left.base,right.num));
            return p.use('.<>t',p.use('.<>s',congruent(left.eq,right.eq)),p.use('.<>t',def,congruent(ad,cb)));
        });
    const sides=(first,second)=>{
        const left=coordinates(p,first,'$b'),right=coordinates(p,second,'$d');
        return {left,right,small:multiply(left.num,right.base),large:multiply(right.num,left.base)};
    };
    const total='$x<=$y|$y<=$x';
    p.lemma('bOrdPairTotal','两个交叉积总能比较',
        '交换两分数的位置，交叉积也恰好交换位置。因此整数的两种比较对应有理数的两种比较。',
        reps.slice(0,2),total,(first,second)=>{
            const {small,large}=sides(first,second);
            const either=p.use('.<>r|',compare(first,second),compare(second,first));
            return p.back(either,p.use('bZtotal',small,large));
        });
    p.lemma('bQtotal','任意两个有理数都可比较',
        '为两个有理数分别取正分母代表。比较结果只涉及 x 和 y，不依赖具体选取的代表。',
        rationals.slice(0,2),total,(first,second)=>withReps(p,[first,second],(...entries)=>p.use('bOrdPairTotal',...entries)));
    const opposite=['$x<=$y','$y<=$x'];
    p.lemma('bOrdPairAnti','双向比较迫使交叉积相等',
        '由整数序的反对称性得 ad=cb，再把 cb 交换为 bc，就能使用分数相等的判据。',
        [...reps.slice(0,2),...opposite],'$x=$y',(first,second,forward,backward)=>{
            const {left,right,small,large}=sides(first,second);
            const equal=p.use('bZanti',small,large,p.to(compare(first,second),forward),p.to(compare(second,first),backward));
            const criterion=p.use('bQeq',left.num,left.valid,right.num,right.valid);
            return p.trans(p.sym(left.eq),p.back(criterion,p.trans(equal,swap(right.num,left.base))),right.eq);
        });
    p.lemma('bQanti','有理数序的反对称性',
        '取同一对正分母代表解释两个方向的不等式，交叉积相等就说明 x=y。',
        [...rationals.slice(0,2),...opposite],'$x=$y',(first,second,forward,backward)=>
            withReps(p,[first,second],(...entries)=>p.use('bOrdPairAnti',...entries,forward,backward)));
    const sequence=['$x<=$y','$y<=$z'];
    const shift=(left,right,factor,order,sign)=>p.use('bZscale',left,right,factor,order,sign);
    p.lemma('bOrdChain','把中间分数的分母留作公共因子',
        '设 x=a/b，y=c/d，z=e/f。先给 ad≤cb 同乘 f，再给 cf≤ed 同乘 b。把两条不等式接起来得到 (af)d≤(eb)d，消去正因子 d。',
        [...reps.slice(0,3),...sequence],'$x<=$z',(first,second,third,lower,upper)=>{
            const {left,right:mid,small,large}=sides(first,second);
            const right=coordinates(p,third,'$f');
            const sign=entry=>nonnegative(entry.base,p.right(entry.positiveDen));
            const from=shift(small,large,right.base,p.to(compare(first,second),lower),sign(right));
            const to=shift(multiply(mid.num,right.base),multiply(right.num,mid.base),left.base,
                p.to(compare(second,third),upper),sign(left));
            const common=multiply(multiply(mid.num,right.base),left.base);
            const start=multiply(left.num,right.base),end=multiply(right.num,left.base);
            const rotate=(num,base,other)=>p.use('bZswap',num,base,other);
            const head=p.to(congruent(rotate(left.num,mid.base,right.base),rotate(mid.num,left.base,right.base)),from);
            const tail=p.to(congruent(p.refl('$c*$f*$b'),rotate(right.num,mid.base,left.base)),to);
            const joined=p.use('bZtrans',multiply(start,mid.base),common,multiply(end,mid.base),head,tail);
            return p.back(compare(first,third),p.use('bZposCancel',start,end,mid.base,p.right(mid.positiveDen),joined));
        });
    p.lemma('bQtrans','有理数序的传递性',
        '只为中间数 y 选一次代表。这样两次比较用的是同一分子和同一分母，通分后便能衔接。',
        [...rationals.slice(0,3),...sequence],'$x<=$z',(first,second,third,lower,upper)=>
            withReps(p,[first,second,third],(...entries)=>p.use('bOrdChain',...entries,lower,upper)));
    const signs='(0q<=$x<>+0<=$a)&($x<=0q<>$a<=+0)';
    p.lemma('bOrdSigns','正分母分数的符号由分子决定',
        '用 0/1 代表零。交叉乘积一边是 0·b，另一边是 a·1，化简后可在两个方向比较 a 和零。',
        [reps[0]],signs,entry=>{
            const point=coordinates(p,entry,'$b');
            const origin=p.and(zero(),p.ax('bOrdUnit'),p.sym(p.ax('dQ0')));
            const collapse=p.use('bZzeroMul',point.base);
            const unit=p.trans(swap(point.num,one()),p.use('bZoneMul',point.num));
            return p.and(p.use('.<>t',compare(origin,entry),congruent(collapse,unit)),
                p.use('.<>t',compare(entry,origin),congruent(unit,collapse)));
        });
    p.lemma('bQonePos','有理数一严格大于零',
        '把 1/1 的分子与零比较。若 1q=0q，就能把 0q≤1q 的两端交换，得到不可能的 1q≤0q。',
        [],'0q<=1q&~1q=0q',()=>{
            const unit=p.ax('bOrdUnit'),strict=p.right(unit);
            const signs=p.use('bOrdSigns',p.and(one(),unit,p.sym(p.ax('dQ1'))));
            const ge=p.back(p.left(signs),nonnegative(one(),strict));
            const gt=p.back(p.use('.<>rn',p.right(signs)),strict);
            return p.and(ge,p.contra('1q=0q',eq=>[p.to(congruent(p.sym(eq),eq),ge),gt]));
        });
    p.lemma('bOrdColumns','重排四因子乘积的中间两项',
        '把 (ab)(cd) 的括号改为 ((ab)c)d，交换中间两项后，再合并后面两个因子。',
        integers,'($a*$b)*($c*$d)=($a*$c)*($b*$d)',(first,second,third,fourth)=>p.trans(
            p.sym(p.use('bZassoc',multiply(first,second),third,fourth)),
            times(p.use('bZswap',first,second,third),p.refl('$d')),
            p.use('bZassoc',multiply(first,third),second,fourth)));
    p.lemma('bOrdProduct','两个正分母代表相乘',
        '分子相乘，分母相乘。所得分母仍然严格为正，因而接下来还可以直接比较交叉积。',
        reps.slice(0,2),rep('($a*$c)','($b*$d)','($x*$y)'),(first,second)=>{
            const left=coordinates(p,first,'$b'),right=coordinates(p,second,'$d');
            const eq=p.use('bQpairMul',left.num,left.valid,right.num,right.valid);
            return p.and(multiply(left.num,right.num),p.use('bOrdBaseMul',left.positiveDen,right.positiveDen),
                p.trans(p.sym(eq),times(left.eq,right.eq)));
        });
    const comparisons=['0q<=$x','0q<=$y','$x<=$z','$y<=$w'];
    const productOrder='$x*$y<=$z*$w';
    p.lemma('bOrdMultiply','把两条交叉比较相乘',
        '给 x、y、z、w 依次取 a/b、c/d、e/f、g/h。由 x、y 非负可知 af、ch 非负，故 af≤eb 和 ch≤gd 可以相乘。重排后就是 (ac)(fh)≤(eg)(bd)。',
        [...reps,...comparisons],productOrder,(first,second,third,fourth,positiveX,positiveY,lower,upper)=>{
            const [left,right,top,last]=[first,second,third,fourth].map((entry,index)=>coordinates(p,entry,bases[index]));
            const sign=(entry,positive,point,factor)=>{
                const numSign=p.to(p.left(p.use('bOrdSigns',entry)),positive);
                const baseSign=nonnegative(factor.base,p.right(factor.positiveDen));
                const order=shift(zero(),point.num,factor.base,numSign,baseSign);
                return p.rw(p.use('bZzeroMul',factor.base),order,1);
            };
            const order=p.use('bZmono',multiply(left.num,top.base),multiply(right.num,last.base),
                multiply(top.num,left.base),multiply(last.num,right.base),
                sign(first,positiveX,left,top),sign(second,positiveY,right,last),
                p.to(compare(first,third),lower),p.to(compare(second,fourth),upper));
            const columns=(one,two,three,four)=>p.use('bOrdColumns',one.num,two.base,three.num,four.base);
            const cross=p.to(congruent(columns(left,top,right,last),columns(top,left,last,right)),order);
            return p.back(compare(p.use('bOrdProduct',first,second),p.use('bOrdProduct',third,fourth)),cross);
        });
    p.lemma('bQmono','非负有理数的乘法保序',
        '只对较小的两个因子要求非负。为四个有理数各选一个正分母代表，把两次比较归到上一表。',
        [...rationals,...comparisons],productOrder,(first,second,third,fourth,...orders)=>
            withReps(p,[first,second,third,fourth],(...entries)=>p.use('bOrdMultiply',...entries,...orders)));
}

export function reciprocal(p){
    p.lemma('bOrdFlip','正分数的倒数可以交换分子、分母',
        '取 x=a/b，b>0。由 x>0 知 a>0，故 a 能作分母。把 1/1 和 a/b 代入除法定义，再化简 1·b 和 1·a。',
        [reps[0],'~$x<=0q'],rep('$b','$a','(1q/$x)'),(entry,positiveX)=>{
            const point=coordinates(p,entry,'$b');
            const strict=p.to(p.use('.<>rn',p.right(p.use('bOrdSigns',entry))),positiveX);
            const base=p.use('bOrdNZ',point.num,strict);
            const unit=p.use('.Xi',p.ax('.+1@Z'),p.left(p.ax('bOrdUnit')));
            const divisor=p.use('.Xi',p.left(base),point.valid);
            const quotient=p.use('<<dQ/',unit,divisor);
            const simplify=(first,second,term)=>p.trans(p.use('.=r*',first,second),p.use('bZoneMul',term));
            const top=simplify(p.fst('+1','+1'),p.snd('$a','$b'),point.base);
            const bottom=simplify(p.snd('+1','+1'),p.fst('$a','$b'),point.num);
            const flip=p.rw(p.use('.=r()',top,bottom),quotient,-1);
            const result=p.rw(point.eq,p.rw(p.sym(p.ax('dQ1')),flip,1),1);
            return p.and(point.base,base,p.sym(result));
        });
    const orders=['~$x<=0q','~$y<=0q','$y<=$x'];
    const target='1q/$x<=1q/$y';
    p.lemma('bOrdInversePair','倒数的比较复用原来的交叉积',
        '设 x=a/b，y=c/d。由 y≤x 得 cb≤ad，而 b/a≤d/c 需要 bc≤da。两边各交换一次因子即可。',
        [...reps.slice(0,2),...orders],target,(first,second,positiveX,positiveY,order)=>{
            const left=coordinates(p,first,'$b'),right=coordinates(p,second,'$d');
            const cross=p.to(p.use('bOrdCompare',second,first),order);
            const reverse=le(p,p.use('bZcomm',right.num,left.base),p.use('bZcomm',left.num,right.base));
            const invX=p.use('bOrdFlip',first,positiveX),invY=p.use('bOrdFlip',second,positiveY);
            return p.back(p.use('bOrdCompare',invX,invY),p.to(reverse,cross));
        });
    p.lemma('bOrdInverse','为两个正有理数各取一个代表',
        '把 x≥y 写成 y≤x。选取正分母后，两个严格正的条件分别保证两次取倒数都合法。',
        ['$x@Q&~$x<=0q&$y@Q&~$y<=0q','$x>=$y'],target,(facts,ge)=>{
            const [first,positiveX,second,positiveY]=p.split(facts,4);
            const order=p.to(p.ax('d>=','$x','$y'),ge);
            return withReps(p,[first,second],(left,right)=>p.use('bOrdInversePair',left,right,positiveX,positiveY,order));
        });
    return p.finish('正有理数取倒数后次序反向',
        '依次撤去比较条件和正有理数条件，再对 x、y 作全称概括。等号情形也包含在比较中。',
        ()=>p.ax('vv>>bOrdInverse','x','y','x','y'));
}
