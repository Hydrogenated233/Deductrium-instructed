import {classicWorksheet} from './classic-arithmetic.mjs';

const par=p=>'('+p+')';
const op=(a,s,b)=>par(a)+s+par(b);
const eq=(a,b)=>op(a,'=',b);
const mem=(a,b)=>op(a,'@',b);
const conj=(a,b)=>op(a,'&',b);
const implies=(a,b)=>op(a,'>',b);
const neg=p=>'~'+par(p);
const all=(x,p)=>'V'+x+':'+par(p);
const some=(x,p)=>'E'+x+':'+par(p);
const unique=(x,p)=>'E!'+x+':'+par(p);
const subset=(a,b)=>op(a,'<',b);
const pow=x=>'Pow('+x+')';

const left=(w,h)=>w.step('.&1',[h]);
const right=(w,h)=>w.step('.&2',[h]);
const and=(w,a,b)=>w.step('.&',[a,b]);
const to=(w,d,h)=>w.mp(w.step('<.<>2',[d]),h);
const spec=(w,id,...terms)=>terms.reduce((h,t)=>w.spec(h,t),id);

function under(w,kind,term,refs,work){
    const inner=w.nested(kind,term);
    const carried=refs.map(id=>w.lift(id,kind,term));
    return kind==='c'?work(inner,w.ax('.i',term),...carried):work(inner,...carried);
}
const forall=(w,x,refs,work)=>under(w,'v',x,refs,work);
const assume=(w,p,refs,work)=>under(w,'c',p,refs,work);
const selected=(y,w,u)=>some('t',conj(conj(mem(u,w),mem(w,'t')),conj(mem(u,'t'),mem('t',y))));
const remainder=(w,a)=>conj(subset(w,a),neg(eq(w,'{}')));
const choiceStatement=all('a',some('g',all('b',implies(remainder('b','a'),unique('u',selected('g','b','u'))))));

function chooseFromEverySubset(root){
    const a='a',b='b';
    return forall(root,a,[],w=>{
        const table=w.spec(w.ax('.achoice'),pow(a));
        return w.choose(table,'g',[],(c,choiceInto)=>{
            const assigned=forall(c,b,[choiceInto],(u,choiceInto)=>
                assume(u,remainder(b,a),[choiceInto],(v,remainder,choiceInto)=>{
                    const inFamily=to(v,v.ax('dPow',b,a),left(v,remainder));
                    const nonempty=v.mp(v.spec(v.ax('.areg'),b),right(v,remainder));
                    return v.choose(nonempty,'element',[choiceInto,inFamily],(d,found,choiceInto,inFamily)=>{
                        const given=d.mp(spec(d,choiceInto,'element',b),and(d,left(d,found),inFamily));
                        const selection=selected('g',b,'u');
                        const reverseCase=d.choose(given,'chosen',[],(e,criterion)=>{
                            const finalCriterion=forall(e,'candidate',[criterion],(f,criterion)=>{
                                const original=f.spec(criterion,'candidate');
                                const swapped=f.step('.<>',[f.ax('>.=s','candidate','chosen'),f.ax('>.=s','chosen','candidate')]);
                                return f.step('.<>t',[original,swapped]);
                            });
                            const generic=all('candidate',op(selected('g',b,'candidate'),'<>',eq('v','candidate')));
                            return e.exists('v',generic,'chosen',finalCriterion);
                        });
                        const def=d.ax('.E!','u','v',selection);
                        return to(d,def,d.step('e.Vcn',[reverseCase],['u']));
                    });
                }));
            return c.exists('g',all(b,implies(remainder(b,a),unique('u',selected('g',b,'u')))),'g',assigned);
        });
    });
}

export function choiceLemma(q){
    const packs=['.prop','.1st'];
    const worksheet=classicWorksheet({...q,target:choiceStatement,kind:'p'},packs,['.achoice','.areg','.E!']);
    chooseFromEverySubset(worksheet.root);
    return {...worksheet,target:choiceStatement,packs};
}
