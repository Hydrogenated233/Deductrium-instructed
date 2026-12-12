import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {classicWorksheet} from './classic-arithmetic.mjs';
import {choiceLemma} from './classic-wellorder.mjs';

const parser=new ASTParser(),ast=new ASTMgr();
const P=s=>'('+s+')';
const op=(a,o,b)=>P(a)+o+P(b);
const eq=(a,b)=>op(a,'=',b),member=(x,a)=>op(x,'@',a),subset=(a,b)=>op(a,'<',b);
const and=(a,b)=>op(a,'&',b),or=(a,b)=>op(a,'|',b),iff=(a,b)=>op(a,'<>',b),implies=(a,b)=>op(a,'>',b);
const not=p=>'~'+P(p), all=(a,b)=>'V'+a+':'+P(b),exists=(a,b)=>'E'+a+':'+P(b),unique=(a,b)=>'E!'+a+':'+P(b);
const power=a=>'Pow('+a+')', gather=a=>'Union('+a+')', single=a=>'{'+a+'}', attach=(a,b)=>op(a,'U',single(b));
const pair=(a,b)=>'('+a+','+b+')',cross=(a,b)=>op(a,'X',b);
const restricted=(domain,variable,property)=>'{'+variable+'@'+P(domain)+'|'+P(property(variable))+'}';
const truth=eq('{}','{}'),falsehood=not(truth);
const rel=(a,r,b)=>'Rel('+a+','+r+','+b+')';
const well=(a,r)=>'WellOrder('+a+','+r+')';
const order=(a,r)=>'Order('+a+','+r+')';
const compare=(a,b)=>or(subset(a,b),subset(b,a));

function proof(lemmas={}){
    let counter=0;
    const name=()=> (lemmas.locals?'#tower':'fresh')+(++counter);
    const caches=new Map();
    const tag=(w,id)=>({w,id});
    function use(w,h){
        if(h.w===w) return h.id;
        if(!caches.has(w)) caches.set(w,new Map());
        const cache=caches.get(w);
        if(!cache.has(h.id)) cache.set(h.id,w.bring(h.w,h.id));
        return cache.get(h.id);
    }
    const checked=(r,args,call)=>{
        try{return call();}catch(error){
            if(process.env.TRACE_TOWER) console.error(r,args,new Error(String(error)).stack?.split('\n').slice(1,7).join('\n'));
            throw error;
        }
    };
    const run=(w,r,refs=[],args=[])=>checked(r,args,()=>tag(w,w.step(r,refs.map(h=>use(w,h)),args)));
    const ax=(w,r,...args)=>checked(r,args,()=>tag(w,w.ax(r,...args)));
    const mp=(w,a,b)=>run(w,'mp',[a,b]);
    const at=(w,h,...vars)=>vars.reduce((h,x)=>run(w,'<a4',[h],[x]),h);
    const from=(w,r,h)=>run(w,'<<.<>1',[r,h]);
    const to=(w,r,h)=>run(w,'<<.<>2',[r,h]);
    const left=(w,h)=>run(w,'.&1',[h]),right=(w,h)=>run(w,'.&2',[h]);
    const both=(w,a,b)=>run(w,'.&',[a,b]);
    const equivalence=(w,a,b)=>run(w,'.<>',[a,b]);
    const reverse=(w,h)=>run(w,'.=s',[h]);
    const chain=(w,a,b)=>run(w,'.=t',[a,b]);
    const rewrite=(w,h,a,at=1)=>run(w,'<<a8',[h,a],[String(at)]);
    const addOr=(w,h,p,which)=>run(w,'.|'+which,[h],[p]);
    const absurd=(w,a,b,p)=>run(w,'.m',[a,b],[p]);
    const contra=(w,a,b)=>run(w,'<<.a30',[a,b]);
    function V(w,x,body){
        const child=checked('var',[x],()=>w.nested('v',x));
        return tag(w,use(child,body(child,x)));
    }
    function C(w,p,body){
        const child=checked('cond',[p],()=>w.nested('c',p)),hypothesis=checked('identity',[p],()=>w.ax('.i',p));
        return tag(w,use(child,body(child,tag(child,hypothesis))));
    }
    function E(w,x,p,t,h){return checked('exists',[x,p,t],()=>tag(w,w.exists(x,p,t,use(w,h))));}
    function pick(w,h,body){
        const t=name();
        return checked('choose',[t],()=>tag(w,w.choose(use(w,h),t,[],(b,p)=>use(b,body(b,tag(b,p),t)))));
    }
    function cases(w,p,yes,no){
        return run(w,'.m2',[C(w,p,yes),C(w,not(p),no)]);
    }
    function split(w,p,q,h,yes,no){
        return mp(w,run(w,'.|m',[C(w,p,yes),C(w,q,no)]),h);
    }
    const noMember=(w,x)=>at(w,ax(w,'d{}'),x);
    const notEmpty=(w,h)=>run(w,'.=n{}',[h]);
    const one=(w,x)=>to(w,ax(w,'d{.}',x,x),ax(w,'a7',x));
    const same=(w,x,y,h)=>from(w,ax(w,'d{.}',x,y),h);
    const inPow=(w,a,b,h)=>to(w,ax(w,'dPow',a,b),h);
    const underPow=(w,a,b,h)=>from(w,ax(w,'dPow',a,b),h);
    function takeSubset(w,a,b,x,h,n){
        if(lemmas.takeSubset)return run(w,'<<'+lemmas.takeSubset,[h,n]);
        const v=name();
        return mp(w,at(w,from(w,ax(w,'d<',a,v,b),h),x),n);
    }
    function makeSubset(w,a,b,body){
        const v=name(),proof=V(w,v,t=>C(t,member(v,a),(u,n)=>body(u,n,v)));
        return to(w,ax(w,'d<',a,v,b),proof);
    }
    const subRef=(w,a)=>lemmas.subRef?ax(w,lemmas.subRef,a):makeSubset(w,a,a,(b,n)=>n);
    const subEmpty=(w,a)=>lemmas.subEmpty?ax(w,lemmas.subEmpty,a):makeSubset(w,'{}',a,(b,n,x)=>absurd(b,n,noMember(b,x),member(x,a)));
    const subTrans=(w,a,b,c,ab,bc)=>lemmas.subTrans?run(w,'<<'+lemmas.subTrans,[ab,bc]):
        makeSubset(w,a,c,(d,h,x)=>takeSubset(d,b,c,x,bc,takeSubset(d,a,b,x,ab,h)));
    const equalSets=(w,ab,ba)=>run(w,':.&,<.=<',[ab,ba]);
    function setRule(w,A,v,form,x){
        if(v===x) return ax(w,'d{@|}',v,A,form(v));
        return ax(w,':vd{@|},<a4',v,v,x,A,form(v));
    }
    function membersBelow(w,A,v,form,B,sub){
        const expression=restricted(A,v,form);
        return makeSubset(w,expression,B,(b,n,x)=>takeSubset(b,A,B,x,sub,left(b,from(b,setRule(b,A,v,form,x),n))));
    }
    function inAdded(w,a,b,x,h,later=false){
        const choice=later?addOr(w,h,member(x,a),2):addOr(w,h,member(x,single(b)),1);
        return to(w,ax(w,'dU',x,a,single(b)),choice);
    }
    function addedCases(w,a,b,x,h,yes,no){
        return split(w,member(x,a),member(x,single(b)),from(w,ax(w,'dU',x,a,single(b)),h),yes,(u,h)=>no(u,same(u,x,b,h)));
    }
    function included(w,a,b,c,ab,bc){
        if(lemmas.included)return run(w,'<<'+lemmas.included,[ab,bc]);
        return makeSubset(w,attach(a,b),c,(u,h,x)=>addedCases(u,a,b,x,h,(s,n)=>takeSubset(s,a,c,x,ab,n),(s,e)=>rewrite(s,reverse(s,e),bc)));
    }
    const leftIntoAdded=(w,a,b)=>makeSubset(w,a,attach(a,b),(c,h,x)=>inAdded(c,a,b,x,h));
    function unionRule(w,f,x){
        return ax(w,'dUnion',x,name(),f);
    }
    function unionCase(w,f,x,h,body){return pick(w,from(w,unionRule(w,f,x),h),(b,p,d)=>body(b,left(b,p),right(b,p),d));}
    function unionInsert(w,f,a,x,inFamily,inChild){
        const i=name();
        const definition=ax(w,'dUnion',x,i,f);
        return to(w,definition,E(w,i,and(member(i,f),member(x,i)),a,both(w,inFamily,inChild)));
    }
    const proveNot=(w,imp)=>contra(w,imp,mp(w,ax(w,'.ni',truth),ax(w,'a7','{}')));
    function classical(w,p,imp){return mp(w,ax(w,'.ne',p),proveNot(w,imp));}
    return {tag,use,run,ax,mp,at,from,to,left,right,both,equivalence,reverse,chain,rewrite,addOr,absurd,contra,V,C,E,pick,cases,split,
        noMember,notEmpty,one,same,inPow,underPow,takeSubset,makeSubset,subRef,subEmpty,subTrans,equalSets,setRule,membersBelow,
        inAdded,addedCases,included,leftIntoAdded,unionRule,unionCase,unionInsert,proveNot,classical,name};
}

function towerLemmas(q,source,packs,supports){
    const a='$a',b='$b',c='$c',x='$x';
    const recipes={
        takeSubset:(k,w)=>k.C(w,subset(a,b),(v,ab)=>k.C(v,member(x,a),(u,xa)=>k.takeSubset(u,a,b,x,ab,xa))),
        subRef:(k,w)=>k.subRef(w,a),
        subEmpty:(k,w)=>k.subEmpty(w,a),
        subTrans:(k,w)=>k.C(w,subset(a,b),(v,ab)=>k.C(v,subset(b,c),(u,bc)=>k.subTrans(u,a,b,c,ab,bc))),
        included:(k,w)=>k.C(w,subset(a,c),(v,ac)=>k.C(v,member(b,c),(u,bc)=>k.included(u,a,b,c,ac,bc))),
    };
    const names={},formulas=[];
    for(const [key,recipe] of Object.entries(recipes)){
        let name='bookTower'+key[0].toUpperCase()+key.slice(1);
        while(source.deductions[name])name+='R';
        const {root,fs}=classicWorksheet(q,packs,supports);
        const k=proof({locals:true});
        k.use(root,recipe(k,root));
        fs.addMacro(name,'攻略*');
        const {value,conclusion,steps,tempvars}=fs.deductions[name];
        source.addDeduction(name,value,'攻略*',steps,tempvars);
        names[key]=name;
        formulas.push({name,value:parser.stringifyTight(conclusion)});
    }
    return {names,formulas};
}

const select=(g,a,u)=>exists('t',and(and(member(u,a),member(a,'t')),and(member(u,'t'),member('t',g))));
const remaining=(x,a)=>restricted(x,'residual',u=>not(member(u,a)));
const chooseFor=(x,g,a,u)=>select(g,remaining(x,a),u);

function towers(root,X,G,k){
    const {run,mp,at,from,to,left,right,both,V,C,pick,inPow,underPow,takeSubset,makeSubset,subEmpty,subTrans,setRule,
        included,unionCase,name}=k;
    const PX=power(X);
    const closure=(F)=>and(and(member('{}',F),
        all('seed',all('nextPoint',implies(and(member('seed',F),chooseFor(X,G,'seed','nextPoint')),member(attach('seed','nextPoint'),F))))),
        all('part',implies(subset('part',F),member(gather('part'),F))));
    const leastPredicate=a=>all('candidate',implies(closure('candidate'),member(a,'candidate')));
    const T=restricted(PX,'bound',leastPredicate);
    const tInfo=(w,x,h)=>from(w,setRule(w,PX,'bound',leastPredicate,x),h);
    const tPower=(w,x,h)=>left(w,tInfo(w,x,h));
    const tSubset=(w,x,h)=>underPow(w,x,X,tPower(w,x,h));
    const chosen=(w,a,u,h)=>pick(w,h,(c,p)=>left(c,left(c,p)));
    const remRule=(w,a,u)=>setRule(w,X,'residual',p=>not(member(p,a)),u);
    const choiceFrom=(w,a,u,h)=>from(w,remRule(w,a,u),chosen(w,a,u,h));
    const towerData=(w,h)=>[left(w,left(w,h)),right(w,left(w,h)),right(w,h)];
    const grow=(w,F,a,b,closed,na,h)=>mp(w,at(w,towerData(w,closed)[1],a,b),both(w,na,h));
    const joinFamily=(w,A,F,closed,sub)=>mp(w,at(w,towerData(w,closed)[2],A),sub);
    const toT=(w,x,sub,property)=>to(w,setRule(w,PX,'bound',leastPredicate,x),both(w,inPow(w,x,X,sub),property));
    const least=(w,F,closed)=>makeSubset(w,T,F,(a,h,x)=>mp(a,at(a,right(a,tInfo(a,x,h)),F),closed));
    const unionSub=(w,F,B,bound)=>makeSubset(w,gather(F),B,(a,h,x)=>unionCase(a,F,x,h,(b,nF,nD,d)=>takeSubset(b,d,B,x,bound(b,d,nF),nD)));
    const mkTower=(w,F,base,step,union)=>both(w,both(w,base,step),union);
    function stepField(w,F,body){
        const a=name(),b=name();
        return V(w,a,u=>V(u,b,v=>C(v,and(member(a,F),chooseFor(X,G,a,b)),(c,h)=>body(c,a,b,left(c,h),right(c,h)))));
    }
    function unionField(w,F,body){
        const f=name();
        return V(w,f,u=>C(u,subset(f,F),(v,nf)=>body(v,f,nf)));
    }
    function normalizedClosure(w,F,base,step,join){
        const liftS=run(w,'.Vcn',[step],['seed']);
        const liftU=run(w,'v.Vcn',[liftS],['nextPoint']);
        const liftJ=run(w,'.Vcn',[join],['part']);
        return mkTower(w,F,base,liftU,liftJ);
    }
    const minEmpty=V(root,'candidate',u=>C(u,closure('candidate'),(v,h)=>towerData(v,h)[0]));
    const emptyT=toT(root,'{}',subEmpty(root,X),minEmpty);
    const tStep=stepField(root,T,(w,a,b,na,choice)=>{
        const set=attach(a,b),sub=included(w,a,b,X,tSubset(w,a,na),left(w,choiceFrom(w,a,b,choice)));
        const property=V(w,'candidate',u=>C(u,closure('candidate'),(c,h)=>{
            const fact=mp(c,at(c,right(c,tInfo(c,a,na)),'candidate'),h);
            return grow(c,'candidate',a,b,h,fact,choice);
        }));
        return toT(w,set,sub,property);
    });
    const tJoin=unionField(root,T,(w,F,sub)=>{
        const inT=(b,d,h)=>takeSubset(b,F,T,d,sub,h);
        const subsetX=unionSub(w,F,X,(b,d,h)=>tSubset(b,d,inT(b,d,h)));
        const property=V(w,'candidate',u=>C(u,closure('candidate'),(c,h)=>{
            const inside=subTrans(c,F,T,'candidate',sub,least(c,'candidate',h));
            return joinFamily(c,F,'candidate',h,inside);
        }));
        return toT(w,gather(F),subsetX,property);
    });
    const Tclosed=normalizedClosure(root,T,emptyT,tStep,tJoin);
    return {k,X,G,PX,T,closure,Tclosed,emptyT,tSubset,chosen,choiceFrom,remRule,tPower,tInfo,towerData,grow,joinFamily,least,stepField,unionField,normalizedClosure,unionSub};
}
function towerComparability(root,tower,choice){
    const {k,X,G,T,Tclosed,emptyT,chosen,remRule,grow,joinFamily,least,stepField,unionField,normalizedClosure}=tower;
    const {ax,mp,at,from,to,left,right,both,reverse,chain,rewrite,addOr,absurd,V,C,E,pick,cases,split,notEmpty,same,
        takeSubset,makeSubset,subRef,subEmpty,subTrans,equalSets,setRule,membersBelow,inAdded,addedCases,included,
        leftIntoAdded,unionCase,unionInsert,classical,no}=k;
    const good=b=>all('other',implies(member('other',T),compare('other',b)));
    const Good=restricted(T,'goodSet',good);
    const getGood=(w,b,h)=>from(w,setRule(w,T,'goodSet',good,b),h);
    const buildGood=(w,b,n,p)=>to(w,setRule(w,T,'goodSet',good,b),both(w,n,p));
    const into=(w,A,p,x,h)=>from(w,setRule(w,T,A,p,x),h);
    const out=(w,A,p,x,n,r)=>to(w,setRule(w,T,A,p,x),both(w,n,r));

    function sameRemainder(w,a,b,eqab){
        const before=remaining(X,a),after=remaining(X,b);
        const ab=makeSubset(w,before,after,(c,n,x)=>{
            const data=from(c,remRule(c,a,x),n);
            return to(c,remRule(c,b,x),both(c,left(c,data),rewrite(c,eqab,right(c,data))));
        });
        const ba=makeSubset(w,after,before,(c,n,x)=>{
            const data=from(c,remRule(c,b,x),n);
            return to(c,remRule(c,a,x),both(c,left(c,data),rewrite(c,reverse(c,eqab),right(c,data))));
        });
        return equalSets(w,ab,ba);
    }
    function transferChoice(w,a,b,u,eqab,selection){
        const small=remaining(X,a),large=remaining(X,b);
        const same=sameRemainder(w,a,b,eqab);
        return pick(w,selection,(c,h,t)=>{
            const pair=left(c,h),first=rewrite(c,same,left(c,pair)),second=rewrite(c,same,right(c,pair));
            return E(c,'t',and(and(member(u,large),member(large,'t')),and(member(u,'t'),member('t',G))),t,both(c,both(c,first,second),right(c,h)));
        });
    }
    function equalChoice(w,a,u,v,first,second){
        const rest=remaining(X,a), b='u',c='otherValue';
        const nonempty=notEmpty(w,chosen(w,a,u,first));
        const sub=makeSubset(w,rest,X,(x,h,r)=>left(x,from(x,remRule(x,a,r),h)));
        const law=mp(w,at(w,choice,rest),both(w,sub,nonempty));
        const data=from(w,ax(w,'dE!',b,c,select(G,rest,b)),law);
        return mp(w,at(w,right(w,data),u,v),both(w,first,second));
    }
    function squeeze(w,seed,b,k,ab,ba,neq){
        const hasK=classical(w,member(k,b),C(w,not(member(k,b)),(c,noK)=>{
            const lower=makeSubset(c,b,seed,(d,nb,x)=>{
                const inLarge=takeSubset(d,b,attach(seed,k),x,ba,nb);
                return addedCases(d,seed,k,x,inLarge,(e,h)=>h,(e,same)=>absurd(e,rewrite(e,same,nb),noK,member(x,seed)));
            });
            return absurd(c,equalSets(c,ab,lower),neq,falsehood);
        }));
        return included(w,seed,k,b,ab,hasK);
    }
    function joinClosed(w,H,F,sub,P){
        // If join is not above S, none of F's members can contain S.
        const [B,S] = P;
        const result=cases(w,subset(S,gather(F)),(b,h)=>addOr(b,h,subset(gather(F),B),2),(b,noS)=>{
            const go=makeSubset(b,gather(F),B,(c,n,x)=>unionCase(c,F,x,n,(d,inF,nD,D)=>{
                const inH=takeSubset(d,F,H,D,sub,inF);
                const details=into(d,'checked',u=>or(subset(u,B),subset(S,u)),D,inH);
                return split(d,subset(D,B),subset(S,D),right(d,details),
                    (e,p)=>takeSubset(e,D,B,x,p,nD),
                    (e,p)=>{
                        const inside=makeSubset(e,D,gather(F),(f,n,t)=>unionInsert(f,F,D,t,inF,n));
                        return absurd(e,subTrans(e,S,D,gather(F),p,inside),noS,member(x,B));
                    });
            }));
            return addOr(b,go,subset(S,gather(F)),1);
        });
        return result;
    }
    function successorGood(w,B,u,nb,chosenU,goodB){
        const S=attach(B,u),Hprop=a=>or(subset(a,B),subset(S,a)),H=restricted(T,'checked',Hprop);
        const seed=out(w,'checked',Hprop,'{}',emptyT,addOr(w,subEmpty(w,B),subset(S,'{}'),1));
        const step=stepField(w,H,(c,a,v,na,chosenV)=>{
            const ha=into(c,'checked',Hprop,a,na),next=attach(a,v),nt=grow(c,T,a,v,Tclosed,left(c,ha),chosenV);
            const goal=Hprop(next);
            const supplied=split(c,subset(a,B),subset(S,a),right(c,ha),(d,lower)=>
                cases(d,eq(a,B),(e,equal)=>{
                    const selected=transferChoice(e,a,B,v,equal,chosenV);
                    const sameV=equalChoice(e,B,u,v,chosenU,selected);
                    const bottom=makeSubset(e,S,next,(f,h,x)=>
                        addedCases(f,B,u,x,h,(g,h)=>inAdded(g,a,v,x,rewrite(g,reverse(g,equal),h)),
                            (g,eqX)=>{
                                const asV=chain(g,eqX,sameV);
                                const inSingle=to(g,ax(g,'d{.}',x,v),asV);
                                return inAdded(g,a,v,x,inSingle,true);
                            }));
                    return addOr(e,bottom,subset(next,B),2);
                },(e,different)=>{
                    const comparison=mp(e,at(e,goodB,next),nt);
                    return split(e,subset(next,B),subset(B,next),comparison,
                        (f,yes)=>addOr(f,yes,subset(S,next),1),
                        (f,no)=>addOr(f,squeeze(f,a,B,v,lower,no,different),subset(S,next),1));
                }),
                (d,upper)=>addOr(d,subTrans(d,S,a,next,upper,leftIntoAdded(d,a,v)),subset(next,B),2));
            return out(c,'checked',Hprop,next,nt,supplied);
        });
        const join=unionField(w,H,(c,A,sub)=>{
            const intoT=membersBelow(c,T,'checked',Hprop,T,subRef(c,T));
            const next=joinFamily(c,A,T,Tclosed,subTrans(c,A,H,T,sub,intoT));
            return out(c,'checked',Hprop,gather(A),next,joinClosed(c,H,A,sub,[B,S]));
        });
        const closed=normalizedClosure(w,H,seed,step,join);
        const a='other';
        return V(w,a,(c)=>C(c,member(a,T),(d,h)=>{
            const lower=least(d,H,closed), details=into(d,'checked',Hprop,a,takeSubset(d,T,H,a,lower,h));
            return split(d,subset(a,B),subset(S,a),right(d,details),(e,ab)=>
                addOr(e,subTrans(e,a,B,S,ab,leftIntoAdded(e,B,u)),subset(S,a),1),
                (e,sa)=>addOr(e,sa,subset(a,S),2));
        }));
    }
    const gEmpty=V(root,'other',c=>C(c,member('other',T),(d,h)=>addOr(d,subEmpty(d,'other'),subset('other','{}'),2)));
    const gStep=stepField(root,Good,(w,B,u,nb,selection)=>{
        const data=getGood(w,B,nb),next=grow(w,T,B,u,Tclosed,left(w,data),selection);
        return buildGood(w,attach(B,u),next,successorGood(w,B,u,left(w,data),selection,right(w,data)));
    });
    const gJoin=unionField(root,Good,(w,F,sub)=>{
        const intoT=membersBelow(w,T,'goodSet',good,T,subRef(w,T));
        const next=joinFamily(w,F,T,Tclosed,subTrans(w,F,Good,T,sub,intoT));
        const property=V(w,'other',c=>C(c,member('other',T),(d,na)=>{
            const a='other',g=gather(F);
            return cases(d,subset(a,g),(e,h)=>addOr(e,h,subset(g,a),1),(e,nag)=>{
                const lower=makeSubset(e,g,a,(f,h,x)=>unionCase(f,F,x,h,(j,inF,nD,D)=>{
                    const inGood=takeSubset(j,F,Good,D,sub,inF);
                    const comparison=mp(j,at(j,right(j,getGood(j,D,inGood)),a),na);
                    return split(j,subset(a,D),subset(D,a),comparison,(l,ad)=>{
                        const inUnion=makeSubset(l,D,g,(m,h,y)=>unionInsert(m,F,D,y,inF,h));
                        return absurd(l,subTrans(l,a,D,g,ad,inUnion),nag,member(x,a));
                    },(l,da)=>takeSubset(l,D,a,x,da,nD));
                }));
                return addOr(e,lower,subset(a,g),2);
            });
        }));
        return buildGood(w,gather(F),next,property);
    });
    const closed=normalizedClosure(root,Good,buildGood(root,'{}',emptyT,gEmpty),gStep,gJoin);
    const coverage=least(root,Good,closed);
    const compareT=(w,a,b,na,nb)=>{
        const goodB=takeSubset(w,T,Good,b,coverage,nb);
        return mp(w,at(w,right(w,getGood(w,b,goodB)),a),na);
    };
    return {compareT};
}
function towerOrder(root,tower,comparison,choice){
    const {k,X,G,T,Tclosed,emptyT,choiceFrom,remRule,grow,joinFamily,least,stepField,unionField,normalizedClosure}=tower;
    const {compareT}=comparison;
    const {run,ax,mp,at,from,to,left,right,both,equivalence,reverse,chain,rewrite,addOr,absurd,V,C,E,pick,cases,split,
        noMember,notEmpty,one,takeSubset,makeSubset,subRef,subTrans,setRule,membersBelow,inAdded,addedCases,
        unionCase,unionInsert,proveNot,classical,name}=k;
    const unionT=gather(T);
    const nT=(w)=>joinFamily(w,T,T,Tclosed,subRef(w,T));
    const born=(w,F,a,b,na,selection)=>grow(w,F,a,b,Tclosed,na,selection);
    const toBirth=(w,a,x,nx,absent)=>{
        const rest=remaining(X,a),m=to(w,remRule(w,a,x),both(w,nx,absent));
        const sub=makeSubset(w,rest,X,(b,h,y)=>left(b,from(b,remRule(b,a,y),h)));
        const exists=mp(w,at(w,choice,rest),both(w,sub,notEmpty(w,m)));
        return left(w,from(w,ax(w,'dE!','u','unusedValue',select(G,rest,'u')),exists));
    };
    const saturation=makeSubset(root,X,unionT,(w,nx,x)=>{
        const result=classical(w,member(x,unionT),C(w,not(member(x,unionT)),(c,absent)=>{
            const exists=toBirth(c,unionT,x,nx,absent);
            return pick(c,exists,(d,selection,u)=>{
                const absent=right(d,choiceFrom(d,unionT,u,selection));
                const includes=born(d,T,unionT,u,nT(d),selection);
                const nin=inAdded(d,unionT,u,u,one(d,u),true);
                return absurd(d,unionInsert(d,T,attach(unionT,u),u,includes,nin),absent,falsehood);
            });
        }));
        return result;
    });
    const below=(x,y)=>all('cut',implies(member('cut',T),implies(member(y,'cut'),member(x,'cut'))));
    const shell=cross(X,X);
    const pred=(p)=>below('Pr1('+p+')','Pr2('+p+')');
    const Gph=restricted(shell,'row',pred);
    const edge=(a,b)=>rel(a,Gph,b);
    const graphLaw=V(root,'a0',w=>V(w,'b0',v=>C(v,member('a0',X),(j,na)=>
        C(j,member('b0',X),(c,nb)=>{
            const a='a0',b='b0',item=pair(a,b),inProduct=run(c,'.Xi',[na,nb]);
            let def=setRule(c,shell,'row',pred,item);
            def=rewrite(c,reverse(c,ax(c,'.Pr1',a,b)),def);
            def=rewrite(c,reverse(c,ax(c,'.Pr2',b,a)),def);
            const relation=at(c,ax(c,'dRel'),a,b,Gph);
            const forward=C(c,edge(a,b),(d,h)=>pick(d,from(d,relation,h),(e,data)=>
                right(e,from(e,def,rewrite(e,right(e,data),left(e,data))))));
            const backward=C(c,below(a,b),(d,h)=>{
                const z='f',body=and(member(z,Gph),eq(z,item));
                return to(d,relation,E(d,z,body,item,both(d,to(d,def,both(d,inProduct,h)),ax(d,'a7',item))));
            });
            return equivalence(c,forward,backward);
        }))));
    const characterization=(w,a,b,na,nb)=>mp(w,mp(w,at(w,graphLaw,a,b),na),nb);
    const edgeIn=(w,a,b,na,nb,rule)=>to(w,characterization(w,a,b,na,nb),rule);
    const says=(w,behave,D,nD,atY)=>mp(w,mp(w,at(w,behave,D),nD),atY);
    const showBelow=(w,x,y,work)=>V(w,'cut',u=>C(u,member('cut',T),(v,nt)=>C(v,member(y,'cut'),(d,ny)=>work(d,'cut',nt,ny))));
    function compareByCut(w,x,y){
        return cases(w,below(x,y),(e,h)=>addOr(e,h,below(y,x),1),(e,notXY)=>{
            const opposite=showBelow(e,y,x,(c,D,nD,xD)=>classical(c,member(y,D),C(c,not(member(y,D)),(d,noYD)=>{
                const original=V(d,'cut2',u=>C(u,member('cut2',T),(v,nQ)=>C(v,member(y,'cut2'),(f,yQ)=>{
                    const Q='cut2';
                    const comparison=compareT(f,D,Q,nD,nQ);
                    return split(f,subset(D,Q),subset(Q,D),comparison,(g,dq)=>takeSubset(g,D,Q,x,dq,xD),
                        (g,qd)=>absurd(g,takeSubset(g,Q,D,y,qd,yQ),noYD,member(x,Q)));
                })));
                const restored=run(d,'.Vcn',[original],['cut']);
                return absurd(d,restored,notXY,falsehood);
            })));
            return addOr(e,opposite,below(x,y),2);
        });
    }
    const cmpProof=V(root,'cmpa',u=>V(u,'cmpb',v=>compareByCut(v,'cmpa','cmpb')));
    function compareEdges(w,x,y,nx,ny){
        const p=at(w,cmpProof,x,y);
        return split(w,below(x,y),below(y,x),p,
            (v,h)=>addOr(v,edgeIn(v,x,y,nx,ny,h),edge(y,x),1),
            (v,h)=>addOr(v,edgeIn(v,y,x,ny,nx,h),edge(x,y),2));
    }
    function distinct(w,x,y,nx,xy,yx){
        return classical(w,eq(x,y),C(w,not(eq(x,y)),(d,neq)=>{
            const P=a=>and(not(member(x,a)),not(member(y,a)));
            const H=restricted(T,'missesBoth',P);
            const base=to(d,setRule(d,T,'missesBoth',P,'{}'),both(d,emptyT,both(d,noMember(d,x),noMember(d,y))));
            const step=stepField(d,H,(c,a,b,h,selection)=>{
                const info=from(c,setRule(c,T,'missesBoth',P,a),h),next=attach(a,b);
                const into=grow(c,T,a,b,Tclosed,left(c,info),selection),positive=right(c,info);
                function toNew(c,r,inNext,notOld){
                    return addedCases(c,a,b,r,inNext,(d,h)=>absurd(d,h,notOld,eq(r,b)),(d,e)=>e);
                }
                const stop=(c,first,second,toSecond,notFirst,notSecond)=>C(c,member(first,next),(e,h)=>{
                    const other=says(e,toSecond,next,into,h);
                    const isFirst=toNew(e,first,h,notFirst),isSecond=toNew(e,second,other,notSecond);
                    const matching=first===x?chain(e,isFirst,reverse(e,isSecond)):chain(e,isSecond,reverse(e,isFirst));
                    return absurd(e,matching,neq,falsehood);
                });
                const notX=proveNot(c,stop(c,x,y,yx,left(c,positive),right(c,positive)));
                const notY=proveNot(c,stop(c,y,x,xy,right(c,positive),left(c,positive)));
                return to(c,setRule(c,T,'missesBoth',P,next),both(c,into,both(c,notX,notY)));
            });
            const join=unionField(d,H,(c,F,inc)=>{
                const intoT=membersBelow(c,T,'missesBoth',P,T,subRef(c,T));
                const up=joinFamily(c,F,T,Tclosed,subTrans(c,F,H,T,inc,intoT));
                const missing=(c,x,side)=>proveNot(c,C(c,member(x,gather(F)),(b,h)=>
                    unionCase(b,F,x,h,(a,inF,inD,D)=>{
                        const restricted=takeSubset(a,F,H,D,inc,inF);
                        const data=right(a,from(a,setRule(a,T,'missesBoth',P,D),restricted));
                        return absurd(a,inD,side(a,data),falsehood);
                    })));
                return to(c,setRule(c,T,'missesBoth',P,gather(F)),both(c,up,both(c,missing(c,x,left),missing(c,y,right))));
            });
            const closed=normalizedClosure(d,H,base,step,join);
            const everything=least(d,H,closed);
            const inH=takeSubset(d,T,H,unionT,everything,nT(d));
            const absent=left(d,right(d,from(d,setRule(d,T,'missesBoth',P,unionT),inH)));
            return absurd(d,takeSubset(d,X,unionT,x,saturation,nx),absent,falsehood);
        }));
    }
    const total=V(root,'a',u=>V(u,'b',v=>C(v,and(member('a',X),member('b',X)),(w,h)=>{
        const a='a',b='b',na=left(w,h),nb=right(w,h);
        const total=compareEdges(w,a,b,na,nb);
        const symmetry=and(edge(a,b),edge(b,a)),positive=eq(a,b);
        const forward=C(w,symmetry,(c,h)=>{
            const xy=from(c,characterization(c,a,b,na,nb),left(c,h));
            const yx=from(c,characterization(c,b,a,nb,na),right(c,h));
            return distinct(c,a,b,na,xy,yx);
        });
        const back=C(w,positive,(c,h)=>{
            const xy=showBelow(c,a,b,(d,D,nt,nb)=>rewrite(d,reverse(d,h),nb));
            const yx=showBelow(c,b,a,(d,D,nt,nb)=>rewrite(d,h,nb));
            return both(c,edgeIn(c,a,b,na,nb,xy),edgeIn(c,b,a,nb,na,yx));
        });
        return both(w,total,equivalence(w,forward,back));
    })));
    const trans=V(root,'a',u=>V(u,'b',v=>V(v,'c',w=>C(w,and(and(member('a',X),member('b',X)),member('c',X)),(e,h)=>
        C(e,and(edge('a','b'),edge('b','c')),(d,comparisons)=>{
            const a='a',b='b',c='c',na=left(d,left(d,h)),nb=right(d,left(d,h)),nc=right(d,h);
            const ab=from(d,characterization(d,a,b,na,nb),left(d,comparisons));
            const bc=from(d,characterization(d,b,c,nb,nc),right(d,comparisons));
            const ac=showBelow(d,a,c,(f,D,nD,nc)=>says(f,ab,D,nD,says(f,bc,D,nD,nc)));
            return edgeIn(d,a,c,na,nc,ac);
        })))));
    const orderResult=to(root,at(root,ax(root,'dOrder'),X,Gph),both(root,total,trans));
    const leastPoint=V(root,'s',w=>C(w,and(subset('s',X),not(eq('s','{}'))),(v,h)=>{
        const S='s', memberExists=mp(v,at(v,ax(v,'.areg'),S),right(v,h));
        const sub=left(v,h);
        const miss=a=>all('candidatePoint',implies(member('candidatePoint',S),not(member('candidatePoint',a))));
        const F=restricted(T,'avoid',miss),D=gather(F);
        const inclusion=membersBelow(v,T,'avoid',miss,T,subRef(v,T));
        const nD=joinFamily(v,F,T,Tclosed,inclusion);
        const absent=V(v,'candidatePoint',u=>C(u,member('candidatePoint',S),(z,nS)=>{
            const x='candidatePoint';
            return proveNot(z,C(z,member(x,D),(y,nD)=>unionCase(y,F,x,nD,(d,nF,nA,a)=>{
                const definition=from(d,setRule(d,T,'avoid',miss,a),nF);
                return absurd(d,nA,mp(d,at(d,right(d,definition),x),nS),falsehood);
            })));
        }));
        return pick(v,memberExists,(r,entry,someMember)=>{
            const nS=left(r,entry),nX=takeSubset(r,S,X,someMember,sub,nS);
            const hasChoice=toBirth(r,D,someMember,nX,mp(r,at(r,absent,someMember),nS));
            return pick(r,hasChoice,(c,selection,p)=>{
                const B=attach(D,p),nB=grow(c,T,D,p,Tclosed,nD,selection);
                const pX=left(c,choiceFrom(c,D,p,selection)),pD=right(c,choiceFrom(c,D,p,selection)),pB=inAdded(c,D,p,p,one(c,p),true);
                const pS=classical(c,member(p,S),C(c,not(member(p,S)),(e,notPS)=>{
                    const bMiss=V(e,'candidatePoint',u=>C(u,member('candidatePoint',S),(d,nS)=>{
                        const x='candidatePoint';
                        return proveNot(d,C(d,member(x,B),(l,h)=>
                            addedCases(l,D,p,x,h,(g,h)=>absurd(g,h,mp(g,at(g,absent,x),nS),falsehood),
                                (g,eqP)=>absurd(g,rewrite(g,eqP,nS),notPS,falsehood))));
                    }));
                    const inF=to(e,setRule(e,T,'avoid',miss,B),both(e,nB,bMiss));
                    return absurd(e,unionInsert(e,F,B,p,inF,pB),pD,falsehood);
                }));
                const least=V(c,'n',u=>C(u,member('n',S),(b,yS)=>{
                    const y='n',yX=takeSubset(b,S,X,y,sub,yS);
                    const rule=showBelow(b,p,y,(u,H,nH,yH)=>{
                        const relation=compareT(u,B,H,nB,nH);
                        return split(u,subset(B,H),subset(H,B),relation,(d,bh)=>takeSubset(d,B,H,p,bh,pB),
                            (d,hb)=>addedCases(d,D,p,y,takeSubset(d,H,B,y,hb,yH),
                                (e,h)=>absurd(e,h,mp(e,at(e,absent,y),yS),member(p,H)),
                                (e,eqP)=>rewrite(e,eqP,yH)));
                    });
                    return edgeIn(b,p,y,pX,yX,rule);
                }));
                return E(c,'m',and(member('m',S),all('n',implies(member('n',S),edge('m','n')))),p,both(c,pS,least));
            });
        });
    }));
    const wellOrder=to(root,at(root,ax(root,'dWOrder'),X,Gph),both(root,orderResult,leastPoint));
    return E(root,'r',well(X,'r'),Gph,wellOrder);
}
export function towerSketch(q,source){
    if(q.sourceLine!==657) return null;
    const lemma=choiceLemma(q);
    let helper='bookTowerChoice';
    while(source.deductions[helper]) helper+='R';
    const supports=['.=<','.=n{}','.areg','.Xi','.Pr1','.Pr2'];
    const formula=parser.parse(String.fromCodePoint(0x22a2)+lemma.target);
    source.addDeduction(helper,formula,'攻略*',lemma.steps.map(([deductionIdx,conditionIdxs,values])=>({
        deductionIdx,conditionIdxs,replaceValues:values.map(x=>parser.parse(x))
    })),new Set());
    const {names,formulas}=towerLemmas(q,source,lemma.packs,supports);
    const {root,fs,steps,mark,sections}=classicWorksheet(q,lemma.packs,[...supports,...formulas,{name:helper,value:lemma.target}]);
    const k=proof(names);
    mark('用所有封闭集合族定义最小塔','每个塔包含空集，能加入一个选出的新元素，也对任意子族取并封闭。将属于所有这种塔的子集收集起来，得到自身仍封闭的最小塔。');
    const all=k.V(root,'whole',u=>k.pick(u,k.at(u,k.ax(u,helper),'whole'),(v,choice,G)=>{
        const tower=towers(v,'whole',G,k);
        mark('证明最小塔按包含成链','固定一个与塔内所有成员可比的 B。为其后继 S 考查满足 A⊆B 或 S⊆A 的子集族。这个子集族仍是塔，所以最小塔内的 A 都与 S 可比。');
        const comparison=towerComparability(v,tower,choice);
        mark('用塔成员中的出现次序定义良序','塔的并覆盖原集合。把 x≤y 定义为每个包含 y 的塔成员也包含 x。对非空子集先取所有避开它的塔成员之并，再加入第一个不能继续避开的点。');
        return towerOrder(v,tower,comparison,choice);
    }));
    k.run(root,'.Vcn',[all],['x']);
    if(!ast.equal(fs.propositions.at(-1)?.value,parser.parse(q.target))) throw Error('Wrong well-ordering conclusion');
    return {packs:lemma.packs,steps,sections};
}
