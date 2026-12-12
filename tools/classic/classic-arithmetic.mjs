import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {context} from '../fixtures/fs-fixtures.mjs';

const parser = new ASTParser();
const ast = new ASTMgr();
const tight = f => parser.stringifyTight(parser.parse(f));
const binary = (a, op, b) => '(' + a + ')' + op + '(' + b + ')';
const add = (a,b) => binary(a,'+',b);
const mul = (a,b) => binary(a,'*',b);
const eq = (a,b) => binary(a,'=',b);
const succ = a => 'S(' + a + ')';
const iterate = (n,a) => n===0 ? a : succ(iterate(n-1,a));

export function prepareClassicProof(q,packs,extraRules=[]) {
    const gui = context(q,packs);
    const fs = gui.formalSystem;
    for(const rule of extraRules){
        if(typeof rule==='string') gui.addToDeductions(rule);
        else{
            fs.addDeduction(rule.name,parser.parse(String.fromCodePoint(0x22a2)+rule.value),'');
            gui.addToDeductions(rule.name);
        }
    }
    const steps = [], sections = [];
    const mark = (title,why) => sections.push({start:steps.length,title,why});
    function scope(binders = [], facts = new Map(), transport = id=>id, bringFrom) {
        const prefix = binders.map(([kind])=>kind).join('');
        function step(rule, refs=[], args=[]) {
            const name = prefix + rule;
            const values = args.map(tight);
            if (!gui.getDeduction(name)) throw Error('Locked deduction: ' + name);
            let id;
            try{ id = fs.deduct({deductionIdx:name,conditionIdxs:refs,replaceValues:values.map(v=>parser.parse(v))}); }
            catch(e){ if(process.env.TRACE_ARITH) console.log(name,values,refs.map(r=>parser.stringifyTight(fs.propositions[r].value))); throw e; }
            steps.push([name,refs,values]);
            return id;
        }
        const ax = (rule,...args) => step(rule,[],[...binders.map(([,term])=>term),...args]);
        const mp = (imp,fact) => step('mp',[imp,fact]);
        const call = (rule,args,...refs) => refs.reduce(mp,ax(rule,...args));
        const spec = (universal,term) => step('<a4',[universal],[term]);
        const rev = id => step('.=s',[id]);
        const join = (left,right) => step('.=t',[left,right]);
        const change = (equality,line,at=0) => step('<<a8',[equality,line],[String(at)]);
        // Prove a specific congruence by rewriting the right side of reflexivity.
        function body(id){
            let value=fs.propositions[id].value;
            for(const [kind] of binders) value=value.nodes[kind==='v'?value.nodes.length-1:1];
            return value;
        }
        function congruence(equality,term,occurrence=1){
            const old=body(equality).nodes[0];
            function count(node){
                if(ast.equal(old,node)) return 1;
                return (node.nodes??[]).reduce((sum,child)=>sum+count(child),0);
            }
            const countInTerm=count(parser.parse(term));
            const index=countInTerm+(occurrence==='last'?countInTerm:occurrence);
            return step('<<a8',[equality,ax('a7',term)],[String(index)]);
        }
        const lift = (id,kind,term) => step(kind==='v'?'<a6':'<a1',[id],[term]);
        function nested(kind,term) {
            const next = new Map();
            for (const [formula,id] of facts) next.set(formula,lift(id,kind,term));
            const inner = scope([...binders,[kind,term]],next,id=>lift(transport(id),kind,term),
                (ancestor,id)=>lift(bring(ancestor,id),kind,term));
            if(kind==='c') next.set(tight(term),ax('.i',term));
            return inner;
        }
        function nat(term) {
            const key = tight(term+'@N');
            if(facts.has(key)) return facts.get(key);
            const node = parser.parse(term);
            let proof;
            if(node.name==='0') proof=ax('apn1');
            else if(/^\d+$/.test(node.name)&&gui.getDeduction('.'+node.name+'@N')) proof=ax('.'+node.name+'@N');
            else if(node.name==='S'){
                const arg=parser.stringifyTight(node.nodes[0]);
                proof=mp(spec(ax('apn2'),arg),nat(arg));
            }else if(/^\d+$/.test(node.name)){
                const n=Number(node.name);
                proof=change(rev(ax('d'+n)),nat(succ(String(n-1))));
            }else if(node.name==='+'||node.name==='*'){
                const args=node.nodes.map(x=>parser.stringifyTight(x));
                proof=law(node.name==='+'?'.+@N':'.*@N',...args);
            }else throw Error('No natural number premise for ' + term);
            facts.set(key,proof);
            return proof;
        }
        const law=(rule,...terms)=>call(rule,terms,...terms.map(nat));
        const evaluations=new Map();
        function calculate(op,a,b){
            const key=op+a+','+b;
            if(evaluations.has(key))return evaluations.get(key);
            const x=String(a),y=String(b),start=binary(x,op,y);
            let line;
            if(b===0) line=law(op==='+'?'d+1':'d*1',x);
            else {
                const prev=String(b-1);
                line=join(congruence(ax('d'+b),start,a===b?2:1),law(op==='+'?'d+2':'d*2',x,prev));
                const last=calculate(op,a,b-1);
                if(op==='+'){
                    line=join(line,congruence(last,succ(add(x,prev))));
                    line=join(line,rev(ax('d'+(a+b))));
                }else{
                    line=join(line,congruence(last,add(mul(x,prev),x)));
                    line=join(line,calculate('+',a*(b-1),a));
                }
            }
            evaluations.set(key,line);
            return line;
        }
        function inject(a,b){
            let rule=ax('apn4');
            if (/\bx\b/.test(b)) rule=step('.Vcn',[rule],['#inj']);
            return spec(step('v<a4',[rule],[b]),a);
        }
        function contra(imp,negation){
            return mp(step('<.a30',[imp]),negation);
        }
        function unequal(a,b){
            if(b===0) return change(rev(ax('d'+a)),spec(ax('apn3'),String(a-1)));
            if(a===0){
                const sym=step('>.=s',[],[...binders.map(([,term])=>term),String(a),String(b)]);
                return contra(sym,unequal(b,a));
            }
            let imp=inject(String(a-1),String(b-1));
            imp=change(rev(ax('d'+a)),imp);
            imp=change(rev(ax('d'+b)),imp);
            return contra(imp,unequal(a-1,b-1));
        }
                function numeral(n){
            let line=ax('a7',String(n));
            for(let i=n;i>0;i--) line=change(ax('d'+i),line,i===n?2:1);
            return line;
        }
        function shiftLeft(n){
            const x='x',a=String(n);
            const property=y=>eq(add(a,y),iterate(n,y));
            const base=join(calculate('+',n,0),numeral(n));
            const universal=nested('v',x);
            const natural=universal.nested('c',x+'@N');
            const rise=natural.nested('c',property(x));
            const ih=natural.ax('.i',property(x));
            const recursive=rise.law('d+2',a,x);
            const next=rise.join(recursive,rise.congruence(ih,succ(add(a,x))));
            return mp(mp(ax('apn5',property('y'),'y'),base),next);
        }
        function shiftRight(x,n,nx=nat(x)){
            if(n===0) return call('d+1',[x],nx);
            let line=congruence(ax('d'+n),add(x,String(n)),'last');
            line=join(line,call('d+2',[x,String(n-1)],nx,nat(String(n-1))));
            return join(line,congruence(shiftRight(x,n-1,nx),succ(add(x,String(n-1)))));
        }
        function aboveSmall(base,n){
            const zero=spec(ax('apn3'),iterate(n-1,base));
            function raise(i){
                if(i===0) return zero;
                const right=String(i);
                const imp=change(rev(ax('d'+i)),inject(iterate(n+i-1,base),String(i-1)));
                return contra(imp,raise(i-1));
            }
            return raise;
        }
        function oneTimes(){
            const x='x', property=y=>eq(mul('1',y),y);
            const base=calculate('*',1,0);
            const natural=nested('v',x).nested('c',x+'@N');
            const rise=natural.nested('c',property(x));
            const ih=natural.ax('.i',property(x));
            let next=rise.law('d*2','1',x);
            next=rise.join(next,rise.congruence(ih,add(mul('1',x),'1')));
            next=rise.join(next,rise.shiftRight(x,1));
            return mp(mp(ax('apn5',property('y'),'y'),base),next);
        }
        function relation(definition,x,y,nx=nat(x),ny=nat(y)){
            const rule=spec(spec(ax(definition),x),y);
            return mp(mp(rule,nx),ny);
        }
        function choose(exists,variable,refs,callback){
            exists=step('.Ecn',[exists],[variable]);
            const universal=nested('v',variable);
            const condition=parser.stringifyTight(body(exists).nodes[1]);
            const branch=universal.nested('c',condition);
            const inherited=refs.map(id=>universal.lift(lift(id,'v',variable),'c',condition));
            const work=callback(branch,universal.ax('.i',condition),...inherited);
            return step('.Ee',[step('.Emp',[work,exists])]);
        }
        function cases(formula,refs,yes,no){
            const negative='~('+formula+')';
            const options=[[formula,yes],[negative,no]].map(([condition,callback])=>{
                const child=nested('c',condition);
                return callback(child,ax('.i',condition),...refs.map(id=>lift(id,'c',condition)));
            });
            return step('.m2',options);
        }
        const exists = (variable,formula,witness,line) => call('.Erp',[formula,variable,witness],line);
        const remember = (term,id) => facts.set(tight(term+'@N'),id);
        function divides(x,y,witness,product){
            let rule=relation('d/|',x,y);
            rule=step('<.<>2',[rule]);
            const body='z@N&('+mul(x,'z')+'='+y+')';
            const instance=step('.&',[nat(witness),product]);
            const exists=call('.Erp',[body,'z',witness],instance);
            return mp(rule,exists);
        }
        const worksheet={step,ax,mp,call,spec,rev,join,change,congruence,lift,nested,nat,law,calculate,inject,contra,unequal,numeral,shiftLeft,shiftRight,aboveSmall,oneTimes,divides,body,relation,choose,cases,transport,exists,remember,bring};
        function bring(ancestor,id){
            if(ancestor===worksheet) return id;
            if(!bringFrom) throw Error('Proof scope is not an ancestor');
            return bringFrom(ancestor,id);
        }
        return worksheet;
    }
    function newWorksheet(){
        fs.propositions=[];
        steps.length=0;
        sections.length=0;
        return scope();
    }
    function record(name){
        if(!gui.unlockedMacro) throw Error('Locked macro recording: '+name);
        fs.addMacro(name,'攻略*');
        gui.addToDeductions(name);
        return parser.stringifyTight(fs.deductions[name].value);
    }
    return {root:scope(),fs,steps,mark,sections,newWorksheet,record};
}

export {prepareClassicProof as classicWorksheet};

const recipes = {
    709: w => w.unequal(1,2),
    710: w => w.calculate('+',1,0),
    711: w => w.calculate('+',1,1),
    712: w => w.calculate('+',3,4),
    713: w => w.calculate('+',4,3),
    717: w => w.calculate('*',2,2),
    718: w => w.nested('v','x').ax('d*1','x'),
    723: root => excludeSmallSum(root,4,3,false),
    724: root => excludeSmallSum(root,4,0,false),
    725: root => excludeSmallSum(root,4,1,false),
    733: (root,mark) => {
        mark('消去乘积两边的后继','若 5·x=6，则 x 非零。取 x 的前驱并消去乘积新增的五层后继，得到 5·previous0=1。再取一次前驱，就会要求一个后继等于零。');
        const x='x', universal=root.nested('v',x);
        return skipMultiple(universal.nested('c',x+'@N'),x,5,6,universal.ax('.i',x+'@N'));
    },
    735: evenConsecutive,
    737: root => excludeSmallSum(root,5,1,true),
    755: root => {
        const x='x', premise=x+'@N';
        const timesOne=root.spec(root.oneTimes(),x);
        const w=root.nested('c',premise);
        const left=w.divides('1',x,x,timesOne);
        const right=w.divides(x,'0','0',w.law('d*1',x));
        return w.step('.&',[left,right]);
    },
    774: boundedDivisors,
    790: wrongInduction,
    794: wrongSeparation
};

function excludeSmallSum(root,n,k,right){
    const x='x';
    const universallyShifted=right ? null : root.shiftLeft(n);
    const universal=root.nested('v',x);
    const w=universal.nested('c',x+'@N');
    const sum=right ? w.shiftRight(x,n) : universallyShifted;
    const reverse=w.rev(sum);
    return w.change(reverse,w.aboveSmall(x,n-k)(k),1);
}
function enumerate(s,x,k,delta,natural,nd,sum,refs,prove){
    if(k===0){
        const zeros=s.call('.+=0',[x,delta],natural,nd,sum);
        return prove(s,0,s.step('.&1',[zeros]),...refs);
    }
    return s.cases(eq(delta,'0'),[natural,nd,sum,...refs],(b,h,nx,nd,total,...refs)=>{
        total=b.change(h,total,1);
        return prove(b,k,b.change(b.call('d+1',[x],nx),total,1),...refs);
    },(b,h,nx,nd,total,...refs)=>{
        const predecessor=b.mp(b.mp(b.spec(b.ax('.pred'),delta),nd),h);
        const pred='w'+k;
        return b.choose(predecessor,pred,[nx,total,...refs],(c,pair,nx,total,...refs)=>{
            const np=c.step('.&2',[pair]),succEq=c.step('.&1',[pair]);
            total=c.change(succEq,total,1);
            total=c.change(c.call('d+2',[x,pred],nx,np),total,1);
            total=c.change(c.ax('d'+k),total,1);
            return enumerate(c,x,k-1,pred,nx,np,c.mp(c.inject(add(x,pred),String(k-1)),total),refs,prove);
        });
    });
}

function boundedDivisors(root){
    const x='u', goal=x+'/|6', premise='(u@N&~(u=0))&u<=3';
    const universal=root.nested('v',x);
    const w=universal.nested('c',premise);
    const outer=universal.ax('.i',premise);
    const info=w.step('.&1',[outer]),nx=w.step('.&1',[info]),positive=w.step('.&2',[info]);
    const bound=w.step('.&2',[outer]);
    const definition=w.relation('d<=',x,'3',nx);
    const exists=w.mp(w.step('<.<>1',[definition]),bound);
    const result=w.choose(exists,'rest',[nx,positive],(s,pair,nx,nz)=>
        enumerate(s,x,3,'rest',nx,s.step('.&1',[pair]),s.step('.&2',[pair]),[nz],(b,k,e,nz)=>{
            if(k===0) return b.step('.m',[e,nz],[goal]);
            const product=b.ax('.'+k+'*'+(6/k));
            return b.change(b.rev(e),b.divides(String(k),'6',String(6/k),product),1);
        }));
    return root.step('.Vcn',[result],['z']);
}

function skipMultiple(w,x,m,k,nx){
    const commute=w.call('.*s',[String(m),x],w.nat(String(m)),nx);
    return w.change(commute,excludeLeftMultiple(w,x,m,k,nx),1);
}

// In m*x=k, positive k forces x=S(prev). Removing m matching successors
// reduces the target to k-m. If k<m, a successor would have to be zero.
function excludeLeftMultiple(w,x,m,k,nx){
    const factor=String(m), hypothesis=eq(mul(factor,x),String(k)), clash=eq('0','1');
    const assumed=w.nested('c',hypothesis);
    function reduce(s,v,nv,product,target,depth){
        const nf=s.nat(factor);
        const nonzero=positiveFactor(s,factor,v,nf,nv,s.unequal(target,0),product,false);
        const prev='previous'+depth;
        return s.choose(predecessor(s,v,nv,nonzero),prev,[product],(c,pair,total)=>{
            const [same,np]=split(c,pair,2);
            const partial=mul(factor,prev);
            const nPart=c.call('.*@N',[factor,prev],c.nat(factor),np);
            total=c.change(same,total,1);
            total=c.change(c.call('d*2',[factor,prev],c.nat(factor),np),total,1);
            total=c.change(c.shiftRight(partial,m,nPart),total,1);
            const matched=Math.min(m,target);
            for(let j=0;j<matched;j++){
                const digit=target-j;
                total=c.change(c.ax('d'+digit),total,digit===m?2:1);
                total=c.call('.=Se',[iterate(m-j-1,partial),String(digit-1)],total);
            }
            if(target>m) return reduce(c,prev,np,total,target-m,depth+1);
            if(target===m) throw Error('The target is a multiple of '+m);
            const impossible=c.spec(c.ax('apn3'),iterate(m-target-1,partial));
            return c.step('.m',[total,impossible],[clash]);
        });
    }
    const refutation=reduce(assumed,x,w.lift(nx,'c',hypothesis),w.ax('.i',hypothesis),k,0);
    return w.contra(refutation,w.unequal(0,1));
}
const smallFactorOption=(x,i)=>i===3
    ? 'Eoffset:('+conj(member('offset'),eq(x,add('3','offset')))+')'
    : disj(eq(x,String(i)),smallFactorOption(x,i+1));

function classifySmallFactor(root){
    const x='candidate', premise=member(x), all=root.nested('v',x);
    const natural=all.nested('c',premise);
    function classify(w,t,nt,same,depth){
        if(depth===3){
            const commuted=w.call('.+s',['3',t],w.nat('3'),nt);
            const sum=w.join(commuted,w.shiftRight(t,3,nt));
            return w.exists('offset',conj(member('offset'),eq(x,add('3','offset'))),t,
                pack(w,nt,w.join(same,w.rev(sum))));
        }
        const digit=String(depth), zero=eq(t,'0'), tail=smallFactorOption(x,depth+1);
        return w.cases(zero,[nt,same],(b,isZero,_nt,same)=>{
            let equal=b.change(isZero,same,depth===0?2:1);
            if(depth) equal=b.change(b.rev(b.numeral(depth)),equal,1);
            return b.step('.|1',[equal],[tail]);
        },(b,nonzero,nt,same)=>{
            const before='offset'+depth;
            return b.choose(predecessor(b,t,nt,nonzero),before,[same],(c,pair,same)=>{
                const [successor,np]=split(c,pair,2);
                const expanded=c.change(successor,same,depth===0?2:1);
                return c.step('.|2',[classify(c,before,np,expanded,depth+1)],[eq(x,digit)]);
            });
        });
    }
    return classify(natural,x,all.ax('.i',premise),natural.ax('a7',x),0);
}

function useSmallFactor(w,x,nx,handle){
    const options=w.mp(w.spec(w.ax('bookNaturalCases'),x),nx);
    const cases=[0,1,2,3].map(i=>{
        const premise=i===3?smallFactorOption(x,i):eq(x,String(i));
        return handle(w.nested('c',premise),i,w.ax('.i',premise));
    });
    const exhaustive=cases.reduceRight((rest,exact)=>w.step('.|m',[exact,rest]));
    return w.mp(exhaustive,options);
}

function sevenIsOdd(root){
    const t='t', natural=member(t), all=root.nested('v',t);
    const w=all.nested('c',natural), product=eq(mul('2',t),'7');
    return useSmallFactor(w,t,all.ax('.i',natural),(c,i,factor)=>{
        if(i<3){
            const different=c.unequal(2*i,7);
            const literal=c.rev(c.ax('.2*'+i));
            return c.change(c.rev(factor),c.change(literal,different,1),i===2?2:1);
        }
        const prev='twiceOffset';
        return c.choose(factor,prev,[],(b,pair)=>{
            const [np,offset]=split(b,pair,2);
            const shorter=mul('2',prev), nShorter=b.call('.*@N',['2',prev],b.nat('2'),np);
            const denyOne=excludeLeftMultiple(b,prev,2,1,np);
            const assumed=b.nested('c',product);
            const take=id=>b.lift(id,'c',product);
            let expanded=assumed.call('.*+d',['2','3',prev],assumed.nat('2'),assumed.nat('3'),take(np));
            expanded=assumed.change(assumed.ax('.2*3'),expanded,1);
            const instance=assumed.change(take(offset),b.ax('.i',product),1);
            let equation=assumed.join(assumed.rev(expanded),instance);
            equation=assumed.change(assumed.rev(assumed.ax('.6+1')),equation,1);
            equation=assumed.change(assumed.call('.+s',['6',shorter],assumed.nat('6'),take(nShorter)),equation,1);
            equation=assumed.change(assumed.call('.+s',['6','1'],assumed.nat('6'),assumed.nat('1')),equation,1);
            const one=assumed.call('.+e',[shorter,'1','6'],take(nShorter),assumed.nat('1'),assumed.nat('6'),equation);
            return b.contra(one,denyOne);
        });
    });
}

function largeFactorProduct(root){
    const x='factor',y='quot', product=eq(mul(x,y),'7');
    const largeX=smallFactorOption(x,3),largeY=smallFactorOption(y,3);
    const premises=conj(largeX,largeY), all=root.nested('v',x).nested('v',y);
    const large=all.nested('c',premises), assumed=large.nested('c',product);
    const [leftTail,rightTail]=split(large,all.ax('.i',premises),2);
    const lift=id=>large.lift(id,'c',product);
    const u='leftOffset',v='rightOffset';
    const contradiction=assumed.choose(lift(leftTail),u,[lift(rightTail),large.ax('.i',product)],(a,hx,largeY,product)=>
        a.choose(largeY,v,[hx,product],(b,hy,hx,product)=>{
            const [nu,ex]=split(b,hx,2), [nv,ey]=split(b,hy,2);
            const three='3', nine='9', seven='7', two='2', first=add(three,u);
            const nFirst=b.call('.+@N',[three,u],b.nat(three),nu);
            const p=mul(u,three), q=mul(first,v);
            const np=b.call('.*@N',[u,three],nu,b.nat(three));
            const nq=b.call('.*@N',[first,v],nFirst,nv);
            let expanded=b.call('.*+d',[first,three,v],nFirst,b.nat(three),nv);
            expanded=b.change(b.call('.+*d',[three,u,three],b.nat(three),nu,b.nat(three)),expanded,1);
            expanded=b.change(b.ax('.3*3'),expanded,1);
            expanded=b.join(expanded,b.call('.+a',[nine,p,q],b.nat(nine),np,nq));
            const rest=add(p,q), nr=b.call('.+@N',[p,q],np,nq);
            const twoPlus=add(two,rest), nTwoPlus=b.call('.+@N',[two,rest],b.nat(two),nr);
            expanded=b.change(b.rev(b.ax('.7+2')),expanded,1);
            expanded=b.join(expanded,b.call('.+a',[seven,two,rest],b.nat(seven),b.nat(two),nr));
            expanded=b.join(expanded,b.call('.+s',[seven,twoPlus],b.nat(seven),nTwoPlus));
            const instance=b.change(ey,b.change(ex,product,1),1);
            let equation=b.join(b.rev(expanded),instance);
            equation=b.join(equation,b.rev(b.call('.0+',[seven],b.nat(seven))));
            const remainder=b.call('.+e',[twoPlus,'0',seven],nTwoPlus,b.nat('0'),b.nat(seven),equation);
            const twoZero=left(b,b.call('.+=0',[two,rest],b.nat(two),nr,remainder));
            return b.step('.m',[twoZero,b.unequal(2,0)],[eq('0','7')]);
        }));
    return large.contra(contradiction,large.unequal(0,7));
}

function sevenFactorPairs(root){
    const x='factor',y='quot',target='7';
    const input=conj(member(x),member(y),eq(mul(x,y),target));
    const all=root.nested('v',x).nested('v',y), b=all.nested('c',input);
    const [nx,ny,product]=split(b,all.ax('.i',input),3);
    const [isOne,isSeven]=[eq(x,'1'),eq(x,target)], goal=disj(isOne,isSeven);
    const ruleOutZero=(c,clash)=>c.step('.m',[clash,c.unequal(0,7)],[goal]);
    const ruleOutTwo=(c,other,nt,instance)=>{
        const denied=c.mp(c.spec(c.ax('bookSevenOdd'),other),nt);
        return c.step('.m',[instance,denied],[goal]);
    };
    return useSmallFactor(b,x,nx,(c,i,factor)=>{
        const carry=id=>c.bring(b,id);
        if(i===0){
            const instance=c.change(factor,carry(product),1);
            return ruleOutZero(c,c.change(c.call('.0*',[y],carry(ny)),instance,1));
        }
        if(i===1) return c.step('.|1',[factor],[isSeven]);
        if(i===2) return ruleOutTwo(c,y,carry(ny),c.change(factor,carry(product),1));
        return useSmallFactor(c,y,carry(ny),(d,j,quotient)=>{
            const take=id=>d.bring(b,id);
            if(j===3){
                const productBound=d.spec(d.step('v<a4',[d.ax('bookNineBound')],[y]),x);
                const denied=d.mp(productBound,pack(d,d.bring(c,factor),quotient));
                return d.step('.m',[take(product),denied],[goal]);
            }
            const instance=d.change(quotient,take(product),1);
            if(j===0) return ruleOutZero(d,d.change(d.call('d*1',[x],take(nx)),instance,1));
            if(j===1){
                const zero=d.call('d*1',[x],take(nx));
                let unit=d.call('d*2',[x,'0'],take(nx),d.nat('0'));
                unit=d.change(d.rev(d.ax('d1')),unit,1);
                unit=d.change(zero,unit,1);
                unit=d.join(unit,d.call('.0+',[x],take(nx)));
                return d.step('.|2',[d.change(unit,instance,1)],[isOne]);
            }
            const commuted=d.call('.*s',[x,'2'],take(nx),d.nat('2'));
            return ruleOutTwo(d,x,take(nx),d.change(commuted,instance,1));
        });
    });
}

function primeSeven(q,packs){
    const proof=prepareClassicProof(q,packs), {fs,steps}=proof;
    const worksheets=[];
    let root=proof.root;
    function finishSheet(title,why,name){
        const commands=steps.map(([rule,refs,args])=>['d',rule,...refs,...args].join(' '));
        const results=fs.propositions.map(p=>parser.stringifyTight(p.value));
        const sheet={title,why,commands,results};
        if(name){
            sheet.statement=proof.record(name);
            commands.push('m '+name);
            results.push('录得 '+sheet.statement);
        }
        worksheets.push(sheet);
        root=proof.newWorksheet();
    }
    classifySmallFactor(root);
    finishSheet('把自然数分成四类','从一个自然数开始，最多往回数三步。途中遇到零，原数就是 0、1 或 2；能走满三步，原数就等于 3 加上剩下的自然数。','bookNaturalCases');
    sevenIsOdd(root);
    finishSheet('为什么 2×t 不会等于 7','t 是 0、1、2 时，乘积分别是 0、2、4。剩下的 t 都能写成 3+k。如果 2×(3+k)=7，两边消去 6，便有 2×k=1。但 k=0 时左边为 0，k 是后继时左边至少为 2。','bookSevenOdd');
    largeFactorProduct(root);
    finishSheet('为什么两个因子不能都至少是 3','把两个因子写成 3+u 和 3+v。展开后，乘积等于 9 加上若干自然数。如果它等于 7，两边消去 7，就会得到 2 加上一个自然数等于零。','bookNineBound');
    sevenFactorPairs(root);
    finishSheet('列出乘积为 7 的可能情形','设 a×b=7。任一因子为 0，乘积就是 0。前两张乘积表已排除了因子为 2，以及两个因子都至少是 3 的情形。因此必有一个因子为 1，另一个就是 7。','bookSevenFactor');

    const x='factor',y='quot',target='7',falsehood=eq('0',target);
    const intro=root.spec(root.ax('dPrime'),target);
    const factorization=parser.stringifyTight(root.body(intro).nodes[1].nodes[1].nodes[0]);
    const assume=root.nested('c',factorization);
    const rejected=assume.choose(root.ax('.i',factorization),x,[],(a,h)=>{
        const [nx,nonUnit,proper,exists]=split(a,h,4);
        return a.choose(exists,y,[nx,nonUnit,proper],(b,hy,nx,nonUnit,proper)=>{
            const [ny,product]=split(b,hy,2);
            const factors=b.spec(b.step('v<a4',[b.ax('bookSevenFactor')],[y]),x);
            const possible=b.mp(factors,pack(b,nx,ny,product));
            const contradiction=b.step('.|n',[nonUnit,proper]);
            return b.step('.m',[possible,contradiction],[falsehood]);
        });
    });
    const denied=root.contra(rejected,root.unequal(0,7));
    root.mp(root.step('<.<>2',[intro]),pack(root,root.nat(target),denied));
    if(!ast.equal(fs.propositions.at(-1)?.value,parser.parse(q.target))) throw Error('Wrong prime conclusion');
    finishSheet('用素数的定义收尾','展开 dPrime。要推翻 Prime(7)，得找出自然数 a、b，使 a×b=7，同时 a≠1 且 a≠7。上一张表恰好证明了这种分解不存在。再补上 7 是自然数，就得到了目标。');
    return {packs,worksheets};
}
function evenConsecutive(root){
    const product=y=>mul(y,add(y,'1'));
    const property=(y,k)=>k+'@N&('+eq(product(y),mul('2',k))+')';
    const predicate=y=>'Ek:('+property(y,'k')+')';
    const oneTimes=root.oneTimes();
    const zero=root.join(root.law('.0*',add('0','1')),root.rev(root.law('d*1','2')));
    const base=root.exists('k',property('0','k'),'0',root.step('.&',[root.nat('0'),zero]));
    const y='x', z=succ(y), h='h', condition=y+'@N', ih=predicate(y);
    const universal=root.nested('v',y);
    const natural=universal.nested('c',condition);
    const step=natural.nested('c',ih);
    const next=step.choose(natural.ax('.i',ih),h,[],(w,pair)=>{
        w.remember(h,w.step('.&1',[pair]));
        const old=w.step('.&2',[pair]);
        let equal=w.law('d*2',z,z);
        equal=w.change(w.rev(w.shiftRight(z,1)),equal,1);
        equal=w.change(w.law('.S*',y,z),equal,1);
        const oldSucc=w.change(w.shiftRight(y,1),old,1);
        equal=w.change(oldSucc,equal,1);
        equal=w.join(equal,w.law('.+a',mul('2',h),z,z));
        const oneAtZ=w.mp(w.spec(w.transport(oneTimes),z),w.nat(z));
        let double=w.law('.S*','1',z);
        double=w.change(w.rev(w.ax('d2')),double,1);
        double=w.change(oneAtZ,double,1);
        equal=w.change(w.rev(double),equal,1);
        equal=w.join(equal,w.rev(w.law('.*+d','2',h,z)));
        const witness=add(h,z);
        return w.exists('k',property(z,'k'),witness,w.step('.&',[w.nat(witness),equal]));
    });
    const proved=root.mp(root.mp(root.ax('apn5',predicate('y'),'y'),base),next);
    const out=root.nested('v','y'), w=out.nested('c','y@N');
    const atY=w.mp(w.spec(w.transport(proved),'y'),w.nat('y'));
    return w.choose(atY,h,[],(c,pair)=>c.exists('x',eq(product('y'),mul('2','x')),h,c.step('.&2',[pair])));
}
function adjacentMultiples(root){
    const x='a',y='b',u='u',v='v',q='q',nextY=add(y,'1');
    const nx=x+'@N',ny=y+'@N',nz='~('+eq(x,'0')+')',nu='~('+eq(x,'1')+')';
    const premise='(('+nx+'&'+ny+')&'+nz+')&'+nu;
    const a=x+'/|'+y,b=x+'/|('+nextY+')',clash=eq('0','1');
    const all=root.nested('v',x).nested('v',y);
    const required=all.nested('c',premise);
    const first=required.nested('c',a);
    const both=first.nested('c',b);
    const hp=all.ax('.i',premise),left2=required.step('.&1',[hp]),left3=required.step('.&1',[left2]);
    const natX=required.step('.&1',[left3]),natY=required.step('.&2',[left3]);
    const nonzero=required.step('.&2',[left2]),nonUnit=required.step('.&2',[hp]);
    const carry=id=>first.lift(required.lift(id,'c',a),'c',b);
    both.remember(x,carry(natX));
    both.remember(y,carry(natY));
    const y1=both.nat(nextY);
    const quot=(w,f,x,y)=>w.mp(w.step('<.<>1',[w.relation('d/|',x,y)]),f);
    const e1=quot(both,first.lift(required.ax('.i',a),'c',b),x,y);
    const rejected=both.choose(e1,u,[both.nat(x),both.nat(y),y1,carry(nonzero),carry(nonUnit),first.ax('.i',b)],
        (one,hu,nx,ny,y1,nz,nu,later)=>{
            one.remember(x,nx);
            one.remember(nextY,y1);
            const e2=quot(one,later,x,nextY);
            return one.choose(e2,v,[hu,nx,ny,y1,nz,nu],(w,hv,hu,nx,ny,y1,nz,nu)=>{
                const un=w.step('.&1',[hu]),vn=w.step('.&1',[hv]);
                const up=w.step('.&2',[hu]),vp=w.step('.&2',[hv]);
                const order=w.call('.<=|>=',[u,v],un,vn);
                function compare(i,j,ni,nj,pi,pj,mode){
                    const cmp=i+'<='+j,sc=w.nested('c',cmp);
                    const take=id=>w.lift(id,'c',cmp);
                    const def=sc.relation('d<=',i,j,take(ni),take(nj));
                    const e=sc.mp(sc.step('<.<>1',[def]),w.ax('.i',cmp));
                    return sc.choose(e,q,[nx,ny,y1,nz,nu,ni,nj,pi,pj].map(take),
                        (d,hq,nx,ny,y1,nz,nu,ni,nj,pi,pj)=>{
                            const nq=d.step('.&1',[hq]),sum=d.step('.&2',[hq]);
                            const mult=mul(x,q),nm=d.call('.*@N',[x,q],nx,nq);
                            let relation=d.call('.*+d',[x,i,q],nx,ni,nq);
                            relation=d.change(sum,relation,1);
                            relation=d.change(pi,relation,1);
                            relation=d.change(pj,relation,1);
                            if(mode==='down'){
                                const definition=d.relation('d<=',nextY,y,y1,ny);
                                const body='z@N&('+eq(add(nextY,'z'),y)+')';
                                const witness=d.exists('z',body,mult,d.step('.&',[nm,d.rev(relation)]));
                                const bad=d.mp(d.step('<.<>2',[definition]),witness);
                                const no=d.change(d.rev(d.ax('d1')),d.call('.+n<=',[y,'0'],ny,d.nat('0')),1);
                                return d.step('.m',[bad,no],[clash]);
                            }
                            relation=d.rev(relation);
                            relation=d.change(d.call('.+s',[y,mult],ny,nm),relation,1);
                            relation=d.change(d.call('.+s',[y,'1'],ny,d.nat('1')),relation,1);
                            const unit=d.call('.+e',[mult,'1',y],nm,d.nat('1'),ny,relation);
                            const yes=d.nested('c',eq(q,'0'));
                            const zero=eq(q,'0');
                            const zprod=yes.change(d.ax('.i',zero),d.lift(unit,'c',zero),1);
                            const absurd=yes.change(yes.call('d*1',[x],d.lift(nx,'c',zero)),zprod,1);
                            const nonzeroQ=d.contra(absurd,d.unequal(0,1));
                            const pre=d.mp(d.mp(d.spec(d.ax('.pred'),q),nq),nonzeroQ);
                            return d.choose(pre,'p',[nx,nz,nu,unit],(e,hp,nx,nz,nu,unit)=>{
                                const np=e.step('.&2',[hp]),ep=e.step('.&1',[hp]);
                                const ex=e.mp(e.mp(e.spec(e.ax('.pred'),x),nx),nz);
                                return e.choose(ex,'r',[nx,nu,unit,np,ep],(f,hr,nx,nu,unit,np,ep)=>{
                                    const nr=f.step('.&2',[hr]),er=f.step('.&1',[hr]);
                                    const partial=mul(x,'p'), pn=f.call('.*@N',[x,'p'],nx,np);
                                    let total=f.change(ep,unit,1);
                                    total=f.change(f.call('d*2',[x,'p'],nx,np),total,1);
                                    total=f.change(er,total,2);
                                    total=f.change(f.call('d+2',[partial,'r'],pn,nr),total,1);
                                    total=f.change(f.ax('d1'),total,1);
                                    total=f.mp(f.inject(add(partial,'r'),'0'),total);
                                    const zeros=f.call('.+=0',[partial,'r'],pn,nr,total);
                                    const atOne=f.change(f.step('.&2',[zeros]),er,1);
                                    return f.step('.m',[f.change(f.rev(f.ax('d1')),atOne,1),nu],[clash]);
                                });
                            });
                        });
                }
                const upImpossible=compare(u,v,un,vn,up,vp,'up');
                const downImpossible=compare(v,u,vn,un,vp,up,'down');
                return w.mp(w.step('.|m',[upImpossible,downImpossible]),order);
            });
        });
    const negative=first.contra(rejected,first.unequal(0,1));
    return root.step('v.Vcn',[root.step('.Vcn',[negative],['x'])],['y']);
}

const le=(x,y)=>binary(x,'<=',y);
const div=(x,y)=>binary(x,'/|',y);
const non=x=>'~('+x+')';
const member=x=>'('+x+')@N';
const conj=(...parts)=>parts.map(p=>'('+p+')').join('&');
const disj=(a,b)=>binary(a,'|',b);
const eligible=(x,k)=>conj(member(x),le(x,k),non(eq(x,'0')),non(eq(x,'1')));
const primeData=(p,x)=>conj(member(p),non(eq(p,'0')),non(eq(p,'1')),'Prime('+p+')',div(p,x));
const primeDiv=x=>'Ep:('+primeData('p',x)+')';
const primeBound=k=>'Vm:(('+eligible('m',k)+')>'+primeDiv('m')+')';

function pack(w,...ids){return ids.reduce((a,b)=>w.step('.&',[a,b]));}
function left(w,id){return w.step('.&1',[id]);}
function right(w,id){return w.step('.&2',[id]);}
function split(w,id,n){
    return n===2?[left(w,id),right(w,id)]:[...split(w,left(w,id),n-1),right(w,id)];
}
function unfold(w,definition,fact,x,y,nx,ny){
    return w.mp(w.step('<.<>1',[w.relation(definition,x,y,nx,ny)]),fact);
}
function fold(w,definition,x,y,nx,ny,witness,nw,equality){
    const operation=definition==='d<='?add:mul;
    const instance=w.exists('z',conj(member('z'),eq(operation(x,'z'),y)),witness,pack(w,nw,equality));
    return w.mp(w.step('<.<>2',[w.relation(definition,x,y,nx,ny)]),instance);
}
function predecessor(w,x,nx,nz){
    return w.mp(w.mp(w.spec(w.ax('.pred'),x),nx),nz);
}
function lowerBound(w,x,k,nx,nk,bound){
    const end=succ(k), ne=w.mp(w.spec(w.ax('apn2'),k),nk);
    const exists=unfold(w,'d<=',bound,x,end,nx,ne);
    const atTop=eq(x,end),down=le(x,k),zero=eq('diff','0');
    return w.choose(exists,'diff',[nx,nk],(c,pair,nx,nk)=>
        c.cases(zero,[nx,nk,left(c,pair),right(c,pair)],(d,h,nx,nk,nd,sum)=>{
            sum=d.change(h,sum,1);
            sum=d.change(d.call('d+1',[x],nx),sum,1);
            return d.step('.|1',[sum],[down]);
        },(d,h,nx,nk,nd,sum)=>d.choose(predecessor(d,'diff',nd,h),'prev',[nx,nk,sum],(e,p,nx,nk,sum)=>{
            const [same,np]=split(e,p,2);
            sum=e.change(same,sum,1);
            sum=e.change(e.call('d+2',[x,'prev'],nx,np),sum,1);
            sum=e.mp(e.inject(add(x,'prev'),k),sum);
            return e.step('.|2',[fold(e,'d<=',x,k,nx,nk,'prev',np,sum)],[atTop]);
        })));
}
function positiveFactor(w,a,b,na,nb,nproduct,product,first){
    const variable=first?a:b, zero=eq(variable,'0'), t=w.nested('c',zero);
    let contradiction=t.change(w.ax('.i',zero),w.lift(product,'c',zero),1);
    const collapse=first?t.call('.0*',[b],w.lift(nb,'c',zero)):t.call('d*1',[a],w.lift(na,'c',zero));
    contradiction=t.rev(t.change(collapse,contradiction,1));
    return w.contra(contradiction,nproduct);
}

function provePrimeFactor(root){
    const x='i',m='num',upper=succ(x),k='k';
    const baseFor=root.nested('v',m), base=baseFor.nested('c',eligible(m,'0'));
    const [nm,bound,nz]=split(base,baseFor.ax('.i',eligible(m,'0')),4);
    const exists=unfold(base,'d<=',bound,m,'0',nm,base.nat('0'));
    const initial=base.choose(exists,'diff',[nm,nz],(w,pair,nm,nz)=>{
        const [nd,e]=split(w,pair,2);
        const zero=left(w,w.call('.+=0',[m,'diff'],nm,nd,e));
        return w.step('.m',[zero,nz],[primeDiv(m)]);
    });
    const universal=root.nested('v',x);
    const natural=universal.nested('c',member(x));
    const nk=universal.ax('.i',member(x));
    const ih=primeBound(x);
    const induction=natural.nested('c',ih);
    const forNumber=induction.nested('v',m);
    const premise=eligible(m,upper);
    const w=forNumber.nested('c',premise);
    const kn=forNumber.lift(induction.lift(natural.lift(nk,'c',ih),'v',m),'c',premise);
    const old=forNumber.lift(induction.lift(natural.ax('.i',ih),'v',m),'c',premise);
    const [nn,limit,pos,nonUnit]=split(w,forNumber.ax('.i',premise),4);
    const options=lowerBound(w,m,x,nn,kn,limit);
    const same=eq(m,upper),smaller=le(m,x),top=w.nested('c',same),down=w.nested('c',smaller);
    const carry=(id,cond)=>w.lift(id,'c',cond);
    const known=down.mp(down.spec(carry(old,smaller),m),
        pack(down,carry(nn,smaller),w.ax('.i',smaller),carry(pos,smaller),carry(nonUnit,smaller)));
    const prime='Prime('+m+')';
    const branchFacts=[nn,pos,nonUnit,kn,old].map(id=>carry(id,same));
    const settled=top.cases(prime,[...branchFacts,w.ax('.i',same)],
        (p,h,nm,pos,nonUnit)=>{
            let one=p.call('d*2',[m,'0'],nm,p.nat('0'));
            one=p.change(p.rev(p.ax('d1')),one,1);
            one=p.change(p.call('d*1',[m],nm),one,1);
            one=p.join(one,p.call('.0+',[m],nm));
            const self=fold(p,'d/|',m,m,nm,nm,'1',p.nat('1'),one);
            return p.exists('p',primeData('p',m),m,pack(p,nm,pos,nonUnit,h,self));
        },
        (c,h,nm,pos,nonUnit,nk,old,atTop)=>{
            const fromPrime=c.spec(c.ax('dPrime'),m);
            const factorization=parser.stringifyTight(c.body(fromPrime).nodes[1].nodes[1].nodes[0]);
            const notData=c.contra(c.step('<.<>2',[fromPrime]),h);
            const alternatives=c.step('.n&|',[notData]);
            const notNat=non(member(m));
            const noNat=c.nested('c',notNat);
            const absurd=noNat.step('.m',[c.lift(nm,'c',notNat),c.ax('.i',notNat)],[factorization]);
            const hasEx=c.mp(c.step('.|m',[absurd,c.ax('.ne',factorization)]),alternatives);
            const u='factor',v='quotient';
            return c.choose(hasEx,u,[nm,pos,nk,old,atTop],(d,hu,nm,pos,nk,old,atTop)=>{
                const [nu,nu1,proper,exists]=split(d,hu,4);
                return d.choose(exists,v,[nu,nu1,proper,nm,pos,nk,old,atTop],(e,hv,nu,nu1,proper,nm,pos,nk,old,atTop)=>{
                    const [nv,product]=split(e,hv,2);
                    const pu=positiveFactor(e,u,v,nu,nv,pos,product,true),pv=positiveFactor(e,u,v,nu,nv,pos,product,false);
                    const bound=e.choose(predecessor(e,v,nv,pv),'prec',[nu,nm,product],(f,pair,nu,nm,product)=>{
                        const [same,np]=split(f,pair,2), partial=mul(u,'prec');
                        const npart=f.call('.*@N',[u,'prec'],nu,np);
                        const rec=f.call('d*2',[u,'prec'],nu,np);
                        let sum=f.join(f.call('.+s',[u,partial],nu,npart),f.rev(rec));
                        sum=f.change(f.rev(same),sum,1);
                        return fold(f,'d<=',u,m,nu,nm,partial,npart,f.join(sum,product));
                    });
                    const atUpper=e.change(atTop,bound,1);
                    const compare=lowerBound(e,u,x,nu,nk,atUpper);
                    const onlyBelow=le(u,x),equalTop=eq(u,upper);
                    const denied=e.change(atTop,proper,1);
                    const impossibleTop=e.nested('c',equalTop);
                    const noTop=impossibleTop.step('.m',[e.ax('.i',equalTop),e.lift(denied,'c',equalTop)],[onlyBelow]);
                    const below=e.mp(e.step('.|m',[noTop,e.ax('.i',onlyBelow)]),compare);
                    const older=e.mp(e.spec(old,u),pack(e,nu,below,pu,nu1));
                    const p='prime';
                    return e.choose(older,p,[nu,nv,nm,product],(f,hp,nu,nv,nm,product)=>{
                        const [np,pp,np1,prime,divides]=split(f,hp,5);
                        const quot=unfold(f,'d/|',divides,p,u,np,nu);
                        return f.choose(quot,'qd',[np,pp,np1,prime,nv,nm,product],(g,hh,np,pp,np1,prime,nv,nm,product)=>{
                            const [nd,mulEq]=split(g,hh,2), q=mul('qd',v), nq=g.call('.*@N',['qd',v],nd,nv);
                            const association=g.rev(g.call('.*a',[p,'qd',v],np,nd,nv));
                            const resulting=g.change(mulEq,association,1);
                            const divides=fold(g,'d/|',p,m,np,nm,q,nq,g.join(resulting,product));
                            return g.exists('p',primeData('p',m),p,pack(g,np,pp,np1,prime,divides));
                        });
                    });
                });
            });
        });
    const step=w.mp(w.step('.|m',[settled,known]),options);
    return root.mp(root.mp(root.ax('apn5',primeBound(k),k),root.step('.Vcn',[initial],['m'])),root.step('.Vcn',[root.step('vcc.Vcn',[step],['m'])],['x']));
}
const priorRules=[
    {name:'bookCommon775',value:'Vx:(x@N>Ey:(y@N&(~(y=0)&Vz:(((z@N&~(z=0))&z<=x)>z/|y))))'},
    {name:'bookAdjacent779',value:'Vx:Vy:((x@N&y@N&~(x=0)&~(x=1))>(x/|y>~(x/|(y+1))))'}
];

function unboundedPrimes(root,mark){
    mark('证明非零非单位自然数都有素因子','对上界归纳。若上界处的数是合数，取它的一个真因子，对这个更小的数使用归纳假设。');
    const primeFactors=provePrimeFactor(root);
    mark('在公倍数加一中取素因子','取到的素因子若在原来的范围内，就会同时整除公倍数和它的后继。用相邻两个被除数的定理排除这种情况。');
    const x='a',y='multiple',p='prime',ok=member(x),goal='Ey:(Prime(y)&y>=a)';
    const all=root.nested('v',x),w=all.nested('c',ok),nx=all.ax('.i',ok);
    const common=w.mp(w.spec(w.ax('bookCommon775'),x),nx);
    const result=w.choose(common,y,[nx],(b,pair,nx)=>{
        const ny=left(b,pair), pos=left(b,right(b,pair)), bound=right(b,right(b,pair));
        const next=add(y,'1'), nNext=b.call('.+@N',[y,'1'],ny,b.nat('1'));
        const rise=b.shiftRight(y,1,ny);
        const positive=b.change(b.rev(rise),b.spec(b.ax('apn3'),y),1);
        let unit=b.inject(y,'0');
        unit=b.change(b.rev(rise),unit,1);
        unit=b.change(b.rev(b.ax('d1')),unit,1);
        const nonUnit=b.contra(unit,pos);
        const theorem=b.mp(b.spec(b.transport(primeFactors),next),nNext);
        const diagonal=b.call('.<=i',[next],nNext);
        const exists=b.mp(b.spec(theorem,next),pack(b,nNext,diagonal,positive,nonUnit));
        return b.choose(exists,p,[nx,ny,bound],(c,hp,nx,ny,bound)=>{
            const [np,pp,np1,prime,nextDiv]=split(c,hp,5);
            const leq=le(p,x),ge=le(x,p),right=c.nested('c',leq),pLeq=c.ax('.i',leq);
            const carry=id=>c.lift(id,'c',leq);
            const prevDiv=right.mp(right.spec(carry(bound),p),pack(right,carry(np),carry(pp),pLeq));
            const consecutive=right.spec(right.step('v<a4',[right.ax('bookAdjacent779')],[y]),p);
            const premises=pack(right,carry(np),carry(ny),carry(pp),carry(np1));
            const forbidden=right.mp(right.mp(consecutive,premises),prevDiv);
            const geFromFalse=right.step('.m',[carry(nextDiv),forbidden],[ge]);
            const ordered=c.call('.<=|>=',[p,x],np,nx);
            const geq=c.mp(c.step('.|m',[geFromFalse,c.ax('.i',ge)]),ordered);
            const symbol=c.mp(c.step('<.<>2',[c.ax('d>=',p,x)]),geq);
            return c.exists('y','Prime(y)&y>=a',p,pack(c,prime,symbol));
        });
    });
    return root.step('.Vcn',[result],['x']);
}
export function arithmeticSketch(q){
    const recipe=q.sourceLine===779?adjacentMultiples:q.sourceLine===780?unboundedPrimes:null;
    if(!recipe) return null;
    const packs=['.prop','.1st','kit+*'];
    const requiresNames=q.sourceLine===780?{bookCommon775:{line:775,rule:'book775L43'},bookAdjacent779:779}:{};
    const rules=['.<=|>=','.+n<=','.<=i',...(q.sourceLine===780?priorRules:[])];
    const {root,fs,steps,mark,sections}=prepareClassicProof(q,packs,rules);
    recipe(root,mark);
    if(!ast.equal(fs.propositions.at(-1)?.value,parser.parse(q.target))) throw Error('Wrong arithmetic sketch: '+q.sourceLine);
    return {packs,steps,sections,requiresNames};
}
function wrongInduction(root){
    const x='x',zero=eq(x,'0'),same=eq(x,x),after=eq(succ(x),x);
    const base=root.ax('>.=s','0',x);
    const universal=root.nested('v',x), natural=universal.nested('c',member(x));
    const premise=binary(same,'>',zero), step=natural.nested('c',premise);
    const collapsed=step.mp(natural.ax('.i',premise),step.ax('a7',x));
    const rise=step.lift(collapsed,'c',after);
    const invalid=root.ax('apn5x',binary(eq('t',x),'>',zero),'t');
    const all=root.mp(root.mp(invalid,base),rise);
    let atOne=root.mp(root.spec(all,'1'),root.nat('1'));
    atOne=root.mp(atOne,root.ax('a7','1'));
    return root.step('.m',[atOne,root.unequal(1,0)],['$1']);
}

function wrongSeparation(root){
    const exists=root.spec(root.ax('asepx','~(z@y)'),'N');
    const contradiction=root.choose(exists,'subset',[],(w,property)=>{
        const yes='0@subset',iff=w.spec(property,'0');
        const inside=w.step('<.<>1',[iff]),outside=w.step('<.<>2',[iff]);
        return w.cases(yes,[inside,outside],(positive,h,inside)=>{
            const opposed=right(positive,positive.mp(inside,h));
            return positive.step('.m',[h,opposed],[eq('0','1')]);
        },(negative,h,inside,outside)=>{
            const opposed=negative.mp(outside,pack(negative,negative.nat('0'),h));
            return negative.step('.m',[opposed,h],[eq('0','1')]);
        });
    });
    return root.step('.m',[contradiction,root.unequal(0,1)],['$1']);
}
export function classicArithmetic(q) {
    if(q.sourceLine===777) return primeSeven(q,['.prop','.1st','kit+*']);
    const recipe = recipes[q.sourceLine];
    if (!recipe) return null;
    const packs = q.sourceLine === 718 ? [] : ['.prop','.1st'];
    if([733,735,774].includes(q.sourceLine)) packs.push('kit+*');
    const {root,fs,steps,mark,sections} = prepareClassicProof(q,packs);
    recipe(root,mark);
    const parsed=parser.parse(q.target);
    const target=q.kind==='d'?parsed.nodes[1].nodes[0]:parsed;
    if(!ast.equal(fs.propositions.at(-1)?.value,target)) throw Error('Wrong arithmetic conclusion: ' + q.sourceLine);
    return {packs,steps,sections};
}
