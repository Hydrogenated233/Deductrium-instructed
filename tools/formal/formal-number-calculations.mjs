import {proof} from './formal-worked-proofs.mjs';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';

const parser = new HSParser();
const add = (a,b) => '('+a+'+'+b+')';
const mul = (a,b) => '('+a+'*'+b+')';
const succ = a => 'S('+a+')';

function arithmetic(work){
    const {step,mp}=work;
    const call=(rule,terms,...facts)=>facts.reduce(mp,step(rule,...terms));
    const change=(equality,predicate,fact)=>mp(step('<a8',equality,predicate,'#'),fact);
    const reverse=equality=>step('.=s',equality);
    const known=new Map();
    function nat(term){
        term=parser.parse(String(term),'item').toString();
        if(known.has(term))return known.get(term);
        const a=parser.parse(term,'item');
        let h;
        if(a.name==='+'||a.name==='*'){
            const ts=a.nodes.map(t=>t.toString());
            h=call(a.name==='+'?'.+@N':'.*@N',ts,...ts.map(nat));
        }else if(a.name==='S'){
            const u=a.nodes[0].toString();
            h=mp(work.spec(step('apn2'),u),nat(u));
        }else h=term==='0'?step('apn1'):step('.'+term+'@N');
        known.set(term,h);
        return h;
    }
    function given(term){
        const id=step('hyp',term+'∈ℕ');
        known.set(parser.parse(term,'item').toString(),id);
        return id;
    }
    const law=(rule,...terms)=>call(rule,terms,...terms.map(nat));
    const chain=(a,b,start)=>change(b,'('+start+')=#',a);
    return {step,mp,call,change,reverse,given,nat,law,chain};
}

function makeSheets(rules){
    const sections=[];
    let bank=new Map(rules);
    function sheet(title,why,name,derive){
        const work=proof(bank);
        derive(work,arithmetic(work));
        if(name)work.step('m',name);
        bank=new Map(work.hs.rules);
        sections.push({title,why,commands:work.cmds});
    }
    return {sheet,sections};
}

function consecutive(rules){
    const {sheet,sections}=makeSheets(rules);
    sheet('怎样从具体对象推出存在式','设每个 x 都不满足 P。在这个全称式中取 x 为已知满足 P 的对象，得到矛盾。再用存在量词的定义推出存在式。','bookEvenExists',({step:s})=>{
        s('a4','$x','¬$P','$A');s('<.a30',1);s('.ni','#sb($P,$x,$A)');s('.t',3,2);
        s('d\\e','$x','$P');s('<.<>2',5);s('.t',4,6);
    });
    sheet('怎样从存在式推出结论','已知存在 x 满足 P，且每个这样的 x 都能推出同一个 Q，就能得到 Q。Q 中不能残留这个临时的 x。','bookEvenUse',({step:s})=>{
        s('hyp','#nf($Q,$x)');s('hyp','∀$x:($P→$Q)');s('hyp','∃$x:$P');s('v<.a30',2);s('<a5',4);
        s('a6','¬$Q','$x');s('.t',6,5);s('<.a31',7);s('d\\e','$x','$P');s('<<.<>1',9,3);s('mp',8,10);
    });
    sheet('把加一写成后继','题面写 y+1，乘法递归却识别 S(y)。将 1 展为 S(0)，再把 y+0 化为 y。','bookEvenSucc',(w,{step:s,given,law,change,reverse})=>{
        given('$n');
        let h=law('d+2','$n','0');
        h=change(reverse(s('d1')),'$n+#=S($n+0)',h);
        change(law('d+1','$n'),'$n+1=S(#)',h);
    });
    sheet('把两份相同的数写成二倍','先算 1*z=z，再将 2*z 展开一次，剩下的两项都是 z。','bookEvenDouble',(w,{step:s,given,law,change})=>{
        given('$z');
        let one=law('.S*','0','$z');
        one=change(s('.=s',s('d1')),'#*$z=0*$z+$z',one);
        one=change(law('.0*','$z'),'1*$z=#+$z',one);
        one=change(law('.0+','$z'),'1*$z=#',one);
        let two=law('.S*','1','$z');
        two=change(s('.=s',s('d2')),'#*$z=1*$z+$z',two);
        change(one,'2*$z=#+$z',two);
    });
    sheet('相邻两数整体加一时，半数增加多少？','从 y(y+1)=2k 出发。新乘积可以写成旧乘积加上两份 S(y)，因此新的半数取 k+S(y)。','bookEvenRise',(w,{step:s,given,nat,law,change,reverse,chain})=>{
        const y='$y',k='$k',z=succ(y),ny=given(y),nk=given(k),old=s('hyp',mul(y,add(y,'1'))+'='+mul('2',k));
        const nz=nat(z),start=mul(z,add(z,'1'));
        const zs=s('bookEvenSucc',nz),ys=s('bookEvenSucc',ny);
        let h=change(reverse(zs),'S($y)*#=(S($y)*S($y))+S($y)',law('d*2',z,z));
        h=change(law('.S*',y,z),start+'=#+S($y)',h);
        const oldNext=change(ys,'$y*#=2*$k',old);
        h=change(oldNext,start+'=(#+S($y))+S($y)',h);
        h=chain(h,law('.+a',mul('2',k),z,z),start);
        h=change(reverse(s('bookEvenDouble',nz)),start+'=(2*$k)+#',h);
        chain(h,reverse(law('.*+d','2',k,z)),start);
    });
    sheet('连同半数属于自然数，一起归纳','只记录“存在 k”会让归纳步缺少运用自然数加法的前提。归纳时多保留 k∈ℕ；最后再取出 k，只提交题目要求的乘积等式。',null,(w,op)=>{
        const {step:s,mp,scope,spec,logic}=w,{nat,law,chain,reverse}=op;
        const base=t=>mul(t,add(t,'1')),C=(t,k)=>k+'∈ℕ∧'+base(t)+'='+mul('2',k),P=t=>'∃k:('+C(t,'k')+')';
        const introduce=(x,p,t,h)=>mp(s('bookEvenExists','('+p+')',x,t),h);
        const zero=nat('0'),eq0=chain(law('.0*',add('0','1')),reverse(law('d*1','2')),base('0'));
        const initial=introduce('k',C('0','k'),'0',s('./\\',zero,eq0));
        const induction=scope('var','y',()=>scope('cond','y∈ℕ',ny=>scope('cond',P('y'),old=>{
            const family=scope('var','k',()=>scope('cond',C('y','k'),h=>{
                const nk=s('./\\1',h),e=s('./\\2',h),z='S(y)';
                const nz=mp(spec(s('apn2'),'y'),ny);
                const sum=op.call('.+@N',['k',z],nk,nz),next=s('bookEvenRise',ny,nk,e);
                return introduce('k',C(z,'k'),add('k',z),s('./\\',sum,next));
            }));
            return s('bookEvenUse',family,old);
        })));
        const all=mp(mp(s('apn5',P('y'),'y'),initial),induction);
        scope('var','y',()=>scope('cond','y∈ℕ',ny=>{
            const exists=mp(spec(all,'y'),ny),body=base('y')+'=2*x';
            const family=scope('var','k',()=>scope('cond',C('y','k'),h=>introduce('x',body,'k',s('./\\2',h))));
            return s('bookEvenUse',family,exists);
        }));
    });
    return sections;
}

function factorial(rules){
    const {sheet,sections}=makeSheets(rules);
    sheet('乘一个十进制数时，分开个位和高位','将 (u+10v)b+c 展成 (ub+c)+10(vb)。这里的 c 是低位送来的进位，不能与 v 相乘。','bookPlaceSpread',(w,{given,law,change,reverse,chain})=>{
        const u='$u',v='$v',b='$b',c='$c',ten='10';
        [u,v,b,c].forEach(given);
        const hi=mul(ten,v),low=mul(u,b),vprod=mul(v,b),high=mul(ten,vprod);
        const start=add(mul(add(u,hi),b),c);
        let h=w.step('a7',start);
        h=change(law('.+*d',u,hi,b),start+'='+add('#',c),h);
        h=change(law('.*a',ten,v,b),start+'='+add(add(low,'#'),c),h);
        h=chain(h,law('.+a',low,high,c),start);
        h=change(law('.+s',high,c),start+'='+add(low,'#'),h);
        chain(h,reverse(law('.+a',low,c,high)),start);
    });
    sheet('把个位产生的进位送入高位','若个位算成 d+10q，高位原本已有 10t，就把这两份十位合并为 10(t+q)。','bookPlaceCarry',(w,{given,law,chain,change,reverse})=>{
        const d='$d',q='$q',t='$t',a=mul('10',q),b=mul('10',t);
        [d,q,t].forEach(given);
        const start=add(add(d,a),b);
        let h=law('.+a',d,a,b);
        h=change(reverse(law('.*+d','10',q,t)),start+'='+add(d,'#'),h);
        change(law('.+s',q,t),start+'='+add(d,mul('10','#')),h);
    });
    sheet('一位算完后，可以递归处理高位','手中两条等式分别给出 ub+c=d+10q，以及 vb+q=t。把它们接到前两张表的等式上，整段输入就变成 d+10t。','bookPlaceStep',(w,{given,nat,change,chain})=>{
        const u='$u',v='$v',b='$b',c='$c',d='$d',q='$q',t='$t';
        const ns=[u,v,b,c,d,q].map(given);
        const vprod=mul(v,b),s=mul('10',vprod);
        const units=w.step('hyp',add(mul(u,b),c)+'='+add(d,mul('10',q))),high=w.step('hyp',add(vprod,q)+'='+t);
        const start=add(mul(add(u,mul('10',v)),b),c);
        let h=w.step('bookPlaceSpread',...ns.slice(0,4));
        h=change(units,start+'='+add('#',s),h);
        h=chain(h,w.step('bookPlaceCarry',ns[4],ns[5],nat(vprod)),start);
        change(high,start+'='+add(d,mul('10','#')),h);
    });
    // Keep decimal words in Horner form, including zero digits. Native proofs
    // of numeral arithmetic are only used for one digit times one digit + carry.
    const decimal=v=>v<10?String(v):add(String(v%10),mul('10',decimal(Math.floor(v/10))));
    let product='1',value=1;
    for(let multiplier=2;multiplier<=9;multiplier++){
        const factor=String(multiplier),before=product,previous=value,result=value*multiplier;
        product=mul(before,factor);value=result;
        const title=multiplier+'! = '+result;
        const words={
            2:'先从 1×2 得到 2。',
            3:'把上一行证明的 1×2 换成 2，再算 2×3。',
            4:'6×4 得到 24，个位写 4，十位写 2。',
            5:'24×5 的个位是 4×5=20，写 0 进 2。高位是 2×5+2=12，于是得到 120。',
            6:'120×6 时，个位 0 仍为 0；2×6=12，向百位进 1，百位为 1×6+1=7。',
            7:'720×7 时，2×7=14 向百位进 1，7×7+1=50；中间的 0 必须留下，因此得到 5040。',
            8:'5040×8 时，4×8=32，百位即使本来为 0，也要接收进位 3；最高位 5×8=40。',
            9:'40320×9 时，2×9=18、3×9+1=28，再把进位 2 交给原来的千位 0。最高位 4×9=36，从高向低读作 362880。'
        };
        sheet(title,words[multiplier],multiplier===9?null:'bookFactor'+multiplier,(w,{step:s,nat,law,change,chain,reverse})=>{
            function smallDigit(lo,carry,explicitHigh){
                const src=add(mul(String(lo),factor),String(carry)),prod=lo*multiplier,sum=prod+carry;
                let h=change(s('.'+lo+'*'+multiplier),src+'='+add('#',String(carry)),s('a7',src));
                h=chain(h,s('.'+prod+'+'+carry),src);
                if(!explicitHigh&&sum<10)return h;
                const next=Math.floor(sum/10),digit=sum%10,rhs=add(String(digit),mul('10',String(next)));
                let r=change(s('.10*'+next),rhs+'='+add(String(digit),'#'),s('a7',rhs));
                r=chain(r,s('.'+digit+'+'+next*10),rhs);
                return chain(h,reverse(r),src);
            }
            function multiply(v,c){
                if(v<10)return smallDigit(v,c,false);
                const u=v%10,hi=Math.floor(v/10),subtotal=u*multiplier+c;
                const digit=subtotal%10,carry=Math.floor(subtotal/10);
                const one=smallDigit(u,c,true),rest=multiply(hi,carry);
                return s('bookPlaceStep',...[String(u),decimal(hi),factor,String(c),String(digit),String(carry)].map(nat),one,rest);
            }
            const hi=decimal(previous),next=decimal(result),bare=mul(hi,factor);
            let h=change(law('d+1',bare),'#='+next,multiply(previous,0));
            if(multiplier>2)h=change(reverse(s('bookFactor'+(multiplier-1))),mul('#',factor)+'='+next,h);
            if(multiplier===9)chain(h,law('.0+',mul('10',decimal(result/10))),product);
        });
    }
    return sections;
}

export function buildNumberCalculations(line,rules){
    if(line===735)return consecutive(rules);
    if(line===761)return factorial(rules);
    return null;
}
