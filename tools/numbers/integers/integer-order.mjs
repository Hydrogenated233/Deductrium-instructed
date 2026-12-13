const names=['$a','$b','$c','$d','$e','$f'];
const naturals=count=>names.slice(0,count).map(term=>term+'@N');
const integersIn=count=>names.slice(0,count).map(term=>term+'@Z');

export function integerOrder(p){
    const plus=(left,right)=>p.use('.=r+',left,right);
    const times=(left,right)=>p.use('.=r*',left,right);
    const congruent=(left,right)=>p.use('bZleCong',left,right);
    const change=(left,right,order)=>p.to(congruent(left,right),order);
    const sum=(left,right)=>p.use('<<.+@N',left,right);
    const product=(left,right)=>p.use('<<.*@N',left,right);
    const swap=(left,right)=>p.use('<<.+s',left,right);
    const assoc=(one,two,three)=>p.use('<<<.+a',one,two,three);
    const total=(left,right)=>p.use('<<.<=|>=',left,right);
    const chain=(...steps)=>steps.reduce((left,right)=>p.use('.<>t',left,right));

    p.lemma('bZleCong','用相等的量替换不等式两端',
        '先替换左端，再替换右端。把两个等式倒过来使用，就能从新不等式回到原式。',
        ['$a=$b','$c=$d'],'($a<=$c<>$b<=$d)',(left,right)=>{
            const replace=(order,first,last)=>p.rw(last,p.rw(first,order,1),-1);
            return p.iff(p.assume('$a<=$c',order=>replace(order,left,right)),
                p.assume('$b<=$d',order=>replace(order,p.sym(left),p.sym(right))));
        });
    p.lemma('bZpairLe','用交叉和比较两个整数',
        '把 (a,b) 和 (c,d) 的投影代入整数序的定义。左端取第一对的 a 和第二对的 d，右端取 b 和 c。',
        naturals(4),'(Z(($a,$b))<=Z(($c,$d))<>$a+$d<=$b+$c)',(pos,neg,head,tail)=>{
            const def=p.use('<<dZ<=',p.use('.Xi',pos,neg),p.use('.Xi',head,tail));
            const left=plus(p.fst('$a','$b'),p.snd('$c','$d'));
            const right=plus(p.snd('$a','$b'),p.fst('$c','$d'));
            return chain(def,congruent(left,right));
        });
    const withReps=(facts,fn)=>{
        const image=p.trans(p.ax('dZ'),p.ax('.{|@}cn','x','#t','NXN','Z(x)'));
        const witnesses=facts.map((fact,index)=>{
            const term=names[index];
            const domain=p.to(p.use('.=r@',p.refl(term),image),fact);
            return p.to(p.ax('d{|@}',term,'#t','NXN','Z(#t)'),domain);
        });
        function take(...reps){
            const index=reps.length;
            if(index===facts.length)return fn(...reps);
            const variable=['#t','#s','#r'][index];
            return p.take(witnesses[index],variable,entry=>{
                const fields=p.to(p.ax('.X',variable,'N','N'),p.left(entry));
                const pair=p.rw(p.left(fields),p.refl('Z('+variable+')'),-1);
                const eq=p.trans(p.sym(p.right(entry)),pair);
                const [pos,neg]=p.split(p.right(fields),2);
                return take(...reps,{pos,neg,eq});
            });
        }
        return take();
    };
    const orderOf=(left,right)=>chain(congruent(left.eq,right.eq),
        p.use('bZpairLe',left.pos,left.neg,right.pos,right.neg));
    function opposite(left,right){
        return chain(orderOf(right,left),congruent(swap(right.pos,left.neg),swap(right.neg,left.pos)));
    }
    p.lemma('bZtotal','任意两个整数都能比较大小',
        '两边的交叉和都是自然数。若第二个和较小，交换两个和里加数的次序，就得到反向的整数不等式。',
        integersIn(2),'$a<=$b|$b<=$a',(...facts)=>withReps(facts,(left,right)=>{
            const orders=p.use('.<>r|',orderOf(left,right),opposite(left,right));
            return p.back(orders,total(sum(left.pos,right.neg),sum(left.neg,right.pos)));
        }));
    p.lemma('bZanti','互相不大于的整数相等',
        '两个不等式给出同一对自然数交叉和的正反比较。自然数的反对称性给出两和相等，再用整数代表的判等条件。',
        [...integersIn(2),'$a<=$b','$b<=$a'],'$a=$b',(one,two,forward,reverse)=>withReps([one,two],(left,right)=>{
            const equal=p.use('<<<<.<=s',sum(left.pos,right.neg),sum(left.neg,right.pos),
                p.to(orderOf(left,right),forward),p.to(opposite(left,right),reverse));
            const pairs=p.use('bZpairEq',left.pos,left.neg,right.pos,right.neg);
            return p.trans(left.eq,p.back(pairs,equal),p.sym(right.eq));
        }));
    function gap(left,right,order,fn){
        const renamed=p.step(':#:vvcc.Ecn<>,vvcc.<>t',[p.ax('d<=')],'#k');
        const def=p.step('v.Vcn',[renamed],'#n');
        const criterion=p.mp(p.spec(def,left.ast.nodes[0],right.ast.nodes[0]),left,right);
        return p.take(p.to(criterion,order),'#k',entry=>fn(p.left(entry),p.right(entry)));
    }
    const rotate=(one,two,three)=>p.trans(assoc(one,two,three),
        plus(p.ax('a7',one.ast.nodes[0]),swap(two,three)),p.sym(assoc(one,three,two)));
    const shift=(one,two,extra)=>p.use('bZshift',one,two,extra);
    p.lemma('bZshift','自然数不等式两边同加一项',
        '若 a+k=b，则 (a+c)+k=b+c。反过来，把左边的 k 移到 c 前面，消去共同的 c，原来的 k 仍是两数的差。',
        naturals(3),'($a<=$b<>$a+$c<=$b+$c)',(one,two,extra)=>{
            const left=sum(one,extra),right=sum(two,extra),keep=p.refl('$c');
            const forward=p.assume('$a<=$b',order=>gap(one,two,order,(diff,eq)=>{
                const joined=p.trans(rotate(one,extra,diff),plus(eq,keep));
                return change(p.refl('$a+$c'),joined,p.use('<<.<=+',left,diff));
            }));
            const reverse=p.assume('$a+$c<=$b+$c',order=>gap(left,right,order,(diff,eq)=>{
                const joined=p.trans(rotate(one,diff,extra),eq);
                const reduced=p.use('<<<<.+e',sum(one,diff),two,extra,joined);
                return change(p.refl('$a'),reduced,p.use('<<.<=+',one,diff));
            }));
            return p.iff(forward,reverse);
        });
    p.lemma('bZchainSums','从两次交叉和比较中消去中间的数对',
        '给 a+d≤b+c 两边加 f，给 c+f≤d+e 两边加 b。中间都是 b+c+f；首尾重新分组，再消去 d。',
        [...naturals(6),'$a+$d<=$b+$c','$c+$f<=$d+$e'],'$a+$f<=$b+$e',
        (pos,neg,head,tail,front,back,first,second)=>{
            const left=sum(pos,tail),mid=sum(neg,head),next=sum(head,back),right=sum(tail,front);
            const from=p.to(shift(left,mid,back),first);
            const to=p.to(shift(next,right,neg),second);
            const meet=p.trans(assoc(neg,head,back),swap(neg,next));
            const joined=p.use('.<=t',sum(left,back),sum(next,neg),sum(right,neg),
                change(p.refl('($a+$d)+$f'),meet,from),to);
            const end=p.trans(swap(right,neg),plus(p.refl('$b'),swap(tail,front)),p.sym(assoc(neg,front,tail)));
            const aligned=change(rotate(pos,tail,back),end,joined);
            return p.back(shift(sum(pos,back),sum(neg,front),tail),aligned);
        });
    p.lemma('bZtrans','整数序的传递性',
        '用同一个数对代表中间整数 b，把 a≤b 和 b≤c 都写成自然数交叉和的不等式。消去中间数对，剩下的条件恰好是 a≤c。',
        [...integersIn(3),'$a<=$b','$b<=$c'],'$a<=$c',(one,two,three,first,second)=>
            withReps([one,two,three],(left,mid,right)=>{
                const joined=p.use('bZchainSums',left.pos,left.neg,mid.pos,mid.neg,right.pos,right.neg,
                    p.to(orderOf(left,mid),first),p.to(orderOf(mid,right),second));
                return p.back(orderOf(left,right),joined);
            }));
    p.lemma('bZnatScale','自然数不等式同乘一个自然数',
        '把 b 写成 a+k，展开 bc 得 ac+kc。因为 kc 是自然数，ac 不超过这个和。',
        [...naturals(3),'$a<=$b'],'$a*$c<=$b*$c',(one,two,factor,order)=>gap(one,two,order,(diff,eq)=>{
            const expand=p.trans(times(p.sym(eq),p.refl('$c')),p.use('<<<.+*d',one,diff,factor));
            const larger=p.use('<<.<=+',product(one,factor),product(diff,factor));
            return change(p.refl('$a*$c'),p.sym(expand),larger);
        }));
    p.lemma('bZbalanceLe','比较交叉积的和',
        '写 c=d+k。两边展开后都有 ad+bd，剩下只需比较 ak 和 bk。这里 k 是自然数，所以 a≤b 就够了。',
        [...naturals(4),'$a<=$b','$d<=$c'],'$a*$c+$b*$d<=$a*$d+$b*$c',
        (one,two,head,tail,order,nonneg)=>gap(tail,head,nonneg,(diff,eq)=>{
            const first=product(one,tail),second=product(two,tail),common=sum(first,second);
            const expand=(value,term)=>p.trans(times(p.refl(term),p.sym(eq)),p.use('<<<.*+d',value,tail,diff));
            const left=p.trans(plus(expand(one,'$a'),p.refl('$b*$d')),rotate(first,product(one,diff),second));
            const right=p.trans(plus(p.refl('$a*$d'),expand(two,'$b')),p.sym(assoc(first,second,product(two,diff))));
            const scaled=p.use('bZnatScale',one,two,diff,order);
            const lower=product(one,diff),upper=product(two,diff);
            const joined=p.to(shift(lower,upper,common),scaled);
            return change(p.trans(swap(lower,common),p.sym(left)),p.trans(swap(upper,common),p.sym(right)),joined);
        }));
    p.lemma('bZpairNonneg','从坐标读出整数的符号',
        '比较 (0,0) 和 (a,b)，条件是 0+b≤0+a，也就是 b≤a。',
        naturals(2),'(+0<=Z(($a,$b))<>$b<=$a)',(pos,neg)=>{
            const zero=p.ax('apn1');
            return chain(congruent(p.ax('dZ0'),p.refl('Z(($a,$b))')),p.use('bZpairLe',zero,zero,pos,neg),
                congruent(p.use('<.0+',neg),p.use('<.0+',pos)));
        });
    function multiply(pos,neg,head,tail){
        const component=(first,second)=>sum(product(pos,first),product(neg,second));
        return {pos:component(head,tail),neg:component(tail,head),eq:p.use('bZpairMul',pos,neg,head,tail)};
    }
    p.lemma('bZscalePairs','非负因子保持交叉和的次序',
        '设原来的交叉和是 x=a+d 和 y=b+c。乘以 (e,f) 以后，两边变成 xe+yf 与 xf+ye。因 f≤e，前者不超过后者。',
        [...naturals(6),'$a+$d<=$b+$c','$f<=$e'],'Z(($a,$b))*Z(($e,$f))<=Z(($c,$d))*Z(($e,$f))',
        (pos,neg,head,tail,front,back,order,nonneg)=>{
            const left=multiply(pos,neg,front,back),right=multiply(head,tail,front,back);
            const collect=(one,two)=>p.use('bZcollect',pos,neg,head,tail,one,two);
            const criterion=chain(orderOf(left,right),congruent(collect(front,back),collect(back,front)));
            return p.back(criterion,p.use('bZbalanceLe',sum(pos,tail),sum(neg,head),front,back,order,nonneg));
        });
    const scale=(left,right,factor,order,nonneg)=>p.use('bZscale',left,right,factor,order,nonneg);
    p.lemma('bZscale','不等式两边同乘一个非负整数',
        '前两个整数只要求 a≤b，可以是负数。第三个整数 c 非负，故其代表的第二坐标不超过第一坐标，这就保证了乘积的次序。',
        [...integersIn(3),'$a<=$b','+0<=$c'],'$a*$c<=$b*$c',(one,two,three,order,nonneg)=>
            withReps([one,two,three],(left,right,factor)=>{
                const sign=chain(congruent(p.refl('+0'),factor.eq),p.use('bZpairNonneg',factor.pos,factor.neg));
                const result=p.use('bZscalePairs',left.pos,left.neg,right.pos,right.neg,factor.pos,factor.neg,
                    p.to(orderOf(left,right),order),p.to(sign,nonneg));
                return p.back(congruent(times(left.eq,factor.eq),times(right.eq,factor.eq)),result);
            }));
    p.lemma('bZmono','两个非负因子分别增大时积不减',
        '先固定 b 得 ab≤cb。由 0≤a≤c 知 c 非负，再固定 c 得 bc≤dc。交换第二个不等式两端的因子，把两步接起来。',
        [...integersIn(4),'+0<=$a','+0<=$b','$a<=$c','$b<=$d'],'$a*$b<=$c*$d',
        (one,two,three,four,firstSign,secondSign,first,second)=>{
            const nonneg=p.use('bZtrans',p.ax('.+0@Z'),one,three,firstSign,first);
            const lower=scale(one,three,two,first,secondSign);
            const upper=change(p.use('bZcomm',two,three),p.use('bZcomm',four,three),scale(two,four,three,second,nonneg));
            return p.use('bZtrans',p.use('bZmul',one,two),p.use('bZmul',three,two),p.use('bZmul',three,four),lower,upper);
        });
    p.lemma('bZsquarePair','任意数对所代表的整数的平方非负',
        '平方的两坐标是 aa+bb 和 ab+ba。若 a≤b，在交叉积比较中取 c=b、d=a；若 b≤a，就交换 a 与 b。两种情形都给出 ab+ba≤aa+bb。',
        naturals(2),'+0<=Z(($a,$b))*Z(($a,$b))',(pos,neg)=>{
            const square=multiply(pos,neg,pos,neg);
            const criterion=chain(congruent(p.refl('+0'),square.eq),p.use('bZpairNonneg',square.pos,square.neg));
            const inequalities=p.either(total(pos,neg),
                order=>p.use('bZbalanceLe',pos,neg,neg,pos,order,order),
                order=>change(swap(product(neg,pos),product(pos,neg)),swap(product(neg,neg),product(pos,pos)),
                    p.use('bZbalanceLe',neg,pos,pos,neg,order,order)));
            return p.back(criterion,inequalities);
        });
    p.lemma('bZpos','非零整数的平方严格为正',
        '先从代表的两个坐标看出平方非负。若平方还不超过零，由反对称性它只能等于零，这与非零整数的积非零矛盾。',
        ['$a@Z','~$a=+0'],'~($a*$a)<=+0',(value,nonzero)=>{
            const nonneg=withReps([value],rep=>p.back(congruent(p.refl('+0'),times(rep.eq,rep.eq)),
                p.use('bZsquarePair',rep.pos,rep.neg)));
            const square=p.use('bZmul',value,value),nz=p.use('bZnz',value,value,nonzero,nonzero);
            return p.contra('$a*$a<=+0',order=>[p.use('bZanti',square,p.ax('.+0@Z'),order,nonneg),nz]);
        });
    p.lemma('bZposCancel','在不等式中消去正整数因子',
        '若 b≤a，乘以正数 c 得 bc≤ac。已知 ac≤bc，故两积相等。此时 c 不为零，可在等式中消去它，得到 a=b。',
        [...integersIn(3),'~$c<=+0','$a*$c<=$b*$c'],'$a<=$b',(one,two,factor,positive,products)=>{
            const cases=p.use('bZtotal',factor,p.ax('.+0@Z'));
            const nonneg=p.mp(p.to(p.ax('d|','$c<=+0','+0<=$c'),cases),positive);
            const nz=p.contra('$c=+0',eq=>[p.back(congruent(eq,p.sym(eq)),nonneg),positive]);
            const lower=p.use('bZmul',one,factor),upper=p.use('bZmul',two,factor);
            return p.either(p.use('bZtotal',one,two),forward=>forward,reverse=>{
                const back=scale(two,one,factor,reverse,nonneg);
                const equal=p.use('bZanti',lower,upper,products,back);
                const original=p.use('bZcancel',one,two,factor,nz,equal);
                return change(p.sym(original),original,reverse);
            });
        });
    p.lemma('bZoneMul','整数一是乘法单位元',
        '用 (1,0) 代表一。与 (u,v) 相乘的第一坐标是 1·u+0·v=u，第二坐标同样化为 v。自然数的 1·u 由 1=S(0) 和后继乘法公式算出。',
        integersIn(1),'+1*$a=$a',value=>withReps([value],rep=>{
            const zero=p.ax('apn1'),one=p.ax('.1@N');
            const expand=p.trans(times(p.ax('dZ1'),rep.eq),p.use('bZpairMul',one,zero,rep.pos,rep.neg));
            const component=(first,second)=>{
                const keep=p.refl(first.ast.nodes[0]);
                const unit=p.trans(times(p.ax('d1'),keep),p.use('<<.S*',zero,first),
                    plus(p.use('<.0*',first),keep),p.use('<.0+',first));
                return p.trans(plus(unit,p.use('<.0*',second)),p.use('<d+1',first));
            };
            const pair=p.use('.=r()',component(rep.pos,rep.neg),component(rep.neg,rep.pos));
            return p.trans(p.rw(pair,expand,-1),p.sym(rep.eq));
        }));
}
