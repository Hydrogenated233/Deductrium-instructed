import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {classicWorksheet} from './classic-arithmetic.mjs';

const parser=new ASTParser(),ast=new ASTMgr();
const pair=(a,b)=>'('+a+','+b+')';
const par=a=>'('+a+')';
const op=(a,s,b)=>par(a)+s+par(b);
const eq=(a,b)=>op(a,'=',b);
const mem=(a,b)=>op(a,'@',b);
const conj=(a,b)=>op(a,'&',b);
const implies=(a,b)=>op(a,'>',b);
const neg=a=>'~'+par(a);
const all=(a,p)=>'V'+a+':'+par(p);
const ex=(a,p)=>'E'+a+':'+par(p);
const nat=a=>mem(a,'N');
const singleton=a=>'{'+a+'}';
const union=(a,b)=>op(a,'U',b);
const successor=a=>union(a,singleton(a));
const s=a=>'S('+a+')';

const left=(w,h)=>w.step('.&1',[h]);
const right=(w,h)=>w.step('.&2',[h]);
const and=(w,a,b)=>w.step('.&',[a,b]);
const from=(w,d,h)=>w.mp(w.step('<.<>1',[d]),h);
const to=(w,d,h)=>w.mp(w.step('<.<>2',[d]),h);
const absurd=(w,a,b,p)=>w.step('.m',[a,b],[p]);
const spec=(w,id,...terms)=>terms.reduce((h,t)=>w.spec(h,t),id);
const unionMember=(w,x,a,b,h)=>from(w,w.ax('dU',x,a,b),h);
const inUnion=(w,x,a,b,h,side=1)=>to(w,w.ax('dU',x,a,b),w.step('.|'+side,[h],[mem(x,side===1?b:a)]));
const inSingleton=(w,x)=>to(w,w.ax('d{.}',x,x),w.ax('a7',x));
const sameSingleton=(w,x,y,h)=>from(w,w.ax('d{.}',x,y),h);
const noZero=(w,x)=>w.spec(w.ax('apn3'),x);

function under(w,kind,term,refs,work){
    const inner=w.nested(kind,term);
    const carried=refs.map(id=>w.lift(id,kind,term));
    return kind==='c'?work(inner,w.ax('.i',term),...carried):work(inner,...carried);
}
const forall=(w,x,refs,work)=>under(w,'v',x,refs,work);
const assume=(w,p,refs,work)=>under(w,'c',p,refs,work);
function disjunction(w,leftForm,rightForm,options,refs,yes,no){
    const accept=assume(w,leftForm,refs,yes),reject=assume(w,rightForm,refs,no);
    return w.mp(w.step('.|m',[accept,reject]),options);
}

const bottom=g=>all('g',implies(mem(pair('0','g'),g),eq('g','omega')));
const earlier=(i,y,g)=>conj(mem(pair(i,'q'),g),eq(y,successor('q')));
const stepCondition=(i,y,g)=>conj(nat(i),mem(pair(s(i),y),g));
const next=(i,y,g)=>ex('q',earlier(i,y,g));
const backwards=g=>all('j',all('z',implies(stepCondition('j','z',g),next('j','z',g))));
const valid=g=>conj(bottom(g),backwards(g));
const witness=(i,y,g)=>conj(valid(g),mem(pair(i,y),g));
const hasGraph=(i,y)=>ex('chain',witness(i,y,'chain'));

function graphBase(root){
    const base=pair('0','omega'), graph=singleton(base);
    const first=forall(root,'low',[],w=>assume(w,mem(pair('0','low'),graph),[],(c,h)=>{
        return c.step('.()2',[sameSingleton(c,pair('0','low'),base,h)]);
    }));
    const second=forall(root,'entry',[],w=>forall(w,'value',[],u=>
        assume(u,stepCondition('entry','value',graph),[],(c,h)=>{
            const eqPair=sameSingleton(c,pair(s('entry'),'value'),base,right(c,h));
            return absurd(c,c.step('.()1',[eqPair]),noZero(c,'entry'),next('entry','value',graph));
        })));
    const lower=root.step('.Vcn',[first],['g']);
    const upper=root.step('v.Vcn',[root.step('.Vcn',[second],['j'])],['z']);
    return root.exists('chain',witness('0','omega','chain'),graph,and(root,and(root,lower,upper),inSingleton(root,base)));
}

function extend(root,i,y){
    const premise=hasGraph(i,y),w=root.nested('c',premise);
    return w.choose(root.ax('.i',premise),'old',[],(b,h)=>{
        const old='old',p=pair(s(i),successor(y)),sn=singleton(p),graph=union(old,sn);
        const conditions=left(b,h),member=right(b,h),origin=left(b,conditions),back=right(b,conditions);
        const first=forall(b,'g',[origin],(universal,origin)=>
            assume(universal,mem(pair('0','g'),graph),[origin],(c,entry,origin)=>{
                const item=pair('0','g'),oldItem=mem(item,old),newItem=mem(item,sn);
                return disjunction(c,oldItem,newItem,unionMember(c,item,old,sn,entry),[origin],
                    (d,h,origin)=>d.mp(d.spec(origin,'g'),h),
                    (d,h)=>{
                        const equal=sameSingleton(d,item,p,h);
                        return absurd(d,d.rev(d.step('.()1',[equal])),noZero(d,i),eq('g','omega'));
                    });
            }));
        const second=forall(b,'j',[back,member],(u,back,member)=>
            forall(u,'z',[back,member],(v,back,member)=>
                assume(v,stepCondition('j','z',graph),[back,member],(c,entry,back,member)=>{
                    const item=pair(s('j'),'z');
                    const nj=left(c,entry);
                    return disjunction(c,mem(item,old),mem(item,sn),unionMember(c,item,old,sn,right(c,entry)),[back,nj,member],
                        (d,h,back,nj)=>{
                            const older=d.mp(spec(d,back,'j','z'),and(d,nj,h));
                            return d.choose(older,'p',[],(e,pairData)=>{
                                const entry=inUnion(e,pair('j','p'),old,sn,left(e,pairData));
                                return e.exists('q',earlier('j','z',graph),'p',and(e,entry,right(e,pairData)));
                            });
                        },(d,h,back,nj,member)=>{
                            const ep=sameSingleton(d,item,p,h);
                            const idx=d.mp(d.inject('j',i),d.step('.()1',[ep]));
                            const entry=d.change(d.rev(idx),inUnion(d,pair(i,y),old,sn,member),1);
                            return d.exists('q',earlier('j','z',graph),y,and(d,entry,d.step('.()2',[ep])));
                        });
                })));
        const added=inUnion(b,p,old,sn,inSingleton(b,p),2);
        return b.exists('chain',witness(s(i),successor(y),'chain'),graph,and(b,and(b,first,second),added));
    });
}

function imageUniqueness(root){
    const body=(i,y)=>conj(nat(i),hasGraph(i,y));
    const value=(i,a)=>all('v',implies(body(i,'v'),eq('v',a)));
    const assertion=i=>ex('image',value(i,'image'));
    const zero=forall(root,'v',[],u=>assume(u,body('0','v'),[],(w,h)=>
        w.choose(right(w,h),'old',[],(b,r)=>b.mp(b.spec(left(b,left(b,r)),'v'),right(b,r)))));
    const start=root.exists('image',value('0','image'),'omega',zero);
    const i='index';
    const step=forall(root,i,[],universal=>assume(universal,nat(i),[],(inside,ni)=>
        assume(inside,assertion(i),[ni],(w,ih,ni)=>w.choose(ih,'a',[ni],(b,prev,ni)=>{
            const next=forall(b,'v',[prev,ni],(universal,prev,ni)=>
                assume(universal,body(s(i),'v'),[prev,ni],(c,graph,prev,ni)=>
                    c.choose(right(c,graph),'past',[prev,ni],(d,r,prev,ni)=>{
                        const back=right(d,left(d,r));
                        const earlier=d.mp(spec(d,back,i,'v'),and(d,ni,right(d,r)));
                        const past='past';
                        return d.choose(earlier,'before',[prev,ni,left(d,r)],(e,h,prev,ni,valid)=>{
                            const membership=left(e,h);
                            const has=e.exists('chain',witness(i,'before','chain'),past,and(e,valid,membership));
                            const known=e.mp(e.spec(prev,'before'),and(e,ni,has));
                            return e.change(known,right(e,h),0);
                        });
                    })));
            return b.exists('image',value(s(i),'image'),successor('a'),next);
        }))));
    const induction=root.ax('apn5',assertion('k'),'k');
    const result=root.mp(root.mp(induction,start),root.step('.Vcn',[step],['x']));
    return forall(root,i,[result],(u,result)=>{
        const local=u.spec(result,i);
        const negNat=neg(nat(i));
        const outside=assume(u,negNat,[],(w,notNat)=>{
            const arbitrary=forall(w,'v',[notNat],(b,notNat)=>
                assume(b,body(i,'v'),[notNat],(c,h,notNat)=>absurd(c,left(c,h),notNat,eq('v','{}'))));
            return w.exists('image',value(i,'image'),'{}',arbitrary);
        });
        return u.step('.m2',[local,outside]);
    });
}

function successorTower(root,mark){
    mark('从零号有序对构造起点','取只含 (0,ω) 的集合作为零步的候选。后继不等于零，所以这个集合还没有需要回溯的后继项。');
    const base=graphBase(root);
    mark('证明每个下标至多对应一个集合','对自然数归纳。后继项由前一个下标的值决定。由归纳假设，前一个下标对应的集合唯一。');
    const unique=imageUniqueness(root);
    const replacement=root.ax('.arepl','index','image','v',conj(nat('index'),hasGraph('index','v')));
    const collected=root.spec(root.mp(replacement,unique),'N');
    mark('用替代公理收集所有值','用自然数作下标。证明收集到的集合含 ω，并把任意一条有限记录加长一步来验证后继封闭。');
    const target=w=>conj(mem('omega',w),all('y',implies(mem('y',w),mem(successor('y'),w))));
    return root.choose(collected,'tower',[base],(w,contents,base)=>{
        const atZero=w.exists('index',conj(nat('index'),conj(nat('index'),hasGraph('index','omega'))),'0',and(w,w.nat('0'),and(w,w.nat('0'),base)));
        const first=to(w,w.spec(contents,'omega'),atZero);
        const closure=forall(w,'y',[contents],(a,contents)=>
            assume(a,mem('y','tower'),[contents],(b,h,contents)=>{
                const indexed=from(b,b.spec(contents,'y'),h);
                return b.choose(indexed,'i',[contents],(c,info,contents)=>{
                    const ni=left(c,info), graph=right(c,right(c,info));
                    const niNext=c.mp(c.spec(c.ax('apn2'),'i'),ni);
                    const yNext=successor('y'),graphNext=c.mp(extend(c,'i','y'),graph);
                    const next=c.exists('index',conj(nat('index'),conj(nat('index'),hasGraph('index',yNext))),s('i'),and(c,niNext,and(c,niNext,graphNext)));
                    return to(c,c.spec(contents,yNext),next);
                });
            }));
        return w.exists('x',target('x'),'tower',and(w,first,closure));
    });
}

const omega='omega', enlarged=successor(omega), product=op(omega,'X',enlarged);
const pr1=q=>'Pr1('+q+')',pr2=q=>'Pr2('+q+')';
const oneOff=(a,b)=>conj(eq(a,'0'),eq(b,omega));
const shifted=(a,b)=>conj(mem(b,omega),eq(a,s(b)));
const map=(a,b)=>op(oneOff(a,b),'|',shifted(a,b));
const graph='{key@'+par(product)+'|'+par(map(pr1('key'),pr2('key')))+'}';
const rel=(a,b)=>'Rel('+a+','+graph+','+b+')';
const related=(a,b,direction)=>direction==='forward'?conj(mem(b,enlarged),rel(a,b)):conj(mem(a,omega),rel(a,b));
const omegaOf=(w,n)=>w.change(w.ax('dN'),n,1);
const natOf=(w,n)=>w.change(w.rev(w.ax('dN')),n,1);
const larger=(w,b,h)=>inUnion(w,b,omega,singleton(omega),h);

function noSelf(root,a){
    const unit=singleton(a),empty=eq(unit,'{}');
    const inUnit=inSingleton(root,a),notEmpty=root.spec(root.ax('d{}'),a);
    const zero=assume(root,empty,[inUnit],(w,h,inUnit)=>w.change(h,inUnit,1));
    const nonempty=root.contra(zero,notEmpty);
    const witness=root.mp(root.spec(root.ax('.areg'),unit),nonempty);
    const impossible=assume(root,mem(a,a),[witness,inUnit],(w,self,witness,inUnit)=>
        w.choose(witness,'pick',[self,inUnit],(b,h,self,inUnit)=>{
            const eqPick=sameSingleton(b,'pick',a,left(b,h));
            const inPick=b.change(b.rev(eqPick),self,2);
            const group=to(b,b.ax('dI',a,'pick',unit),and(b,inPick,inUnit));
            return b.change(right(b,h),group,1);
        }));
    return root.contra(impossible,notEmpty);
}

function characterizeGraph(root){
    const a='aa',b='bb',item=pair(a,b);
    const fact=forall(root,a,[],w=>forall(w,b,[],u=>
        assume(u,mem(a,omega),[],(d,na)=>
            assume(d,mem(b,enlarged),[na],(v,nb,na)=>{
                const inProduct=v.step('.Xi',[na,nb]);
                const comprehension=forall(v,'key',[],t=>t.ax('d{@|}','key',product,map(pr1('key'),pr2('key'))));
                let iff=v.spec(comprehension,item);
                iff=v.change(v.rev(v.ax('.Pr1',a,b)),iff);
                iff=v.change(v.rev(v.ax('.Pr2',b,a)),iff);
                const relation=spec(v,v.ax('dRel'),a,b,graph);
                const forward=assume(v,rel(a,b),[relation,iff],(w,h,relation,iff)=>
                    w.choose(from(w,relation,h),'entry',[iff],(d,p,iff)=>{
                        const membership=d.change(right(d,p),left(d,p),1);
                        return right(d,from(d,iff,membership));
                    }));
                const backward=assume(v,map(a,b),[iff,inProduct,relation],(d,h,iff,inProduct,relation)=>{
                    const member=to(d,iff,and(d,inProduct,h));
                    const value=conj(mem('f',graph),eq('f',item));
                    const witness=d.exists('f',value,item,and(d,member,d.ax('a7',item)));
                    return to(d,relation,witness);
                });
                return v.step('.<>',[forward,backward]);
            }))));
    return (w,a,b,na,nb)=>w.mp(w.mp(spec(w,w.transport(fact),a,b),na),nb);
}

function exactlyOne(w,x,y,exists,unique,direction){
    const property=direction==='forward'?related(x,y,direction):related(y,x,direction);
    return to(w,w.ax('dE!',y,'fresh',property),and(w,exists,unique));
}

function domains(root,characterize,noSelfOmega,direction){
    const forward=direction==='forward', fixed=forward?'x':'y', y=forward?'y':'x';
    const baseSet=forward?omega:enlarged;
    const subtype=forward?enlarged:omega;
    return forall(root,fixed,[],universal=>assume(universal,mem(fixed,baseSet),[],(w,at)=>{
        const property=k=>forward?related(fixed,k,direction):related(k,fixed,direction);
        const anExample=(c,value,own,other,constraint)=>{
            const [a,b,na,nb]=forward?[fixed,value,own,other]:[value,fixed,other,own];
            const relation=to(c,characterize(c,a,b,na,nb),constraint);
            return c.exists(y,property(y),value,and(c,other,relation));
        };
        const whenAtOmega=(c,h,at)=>{
            const zero=omegaOf(c,c.nat('0'));
            if(forward){
                const nb=inUnion(c,omega,omega,singleton(omega),inSingleton(c,omega),2);
                const data=c.step('.|1',[and(c,h,c.ax('a7',omega))],[shifted(fixed,omega)]);
                return anExample(c,omega,at,nb,data);
            }
            const data=c.step('.|1',[and(c,c.ax('a7','0'),h)],[shifted('0',fixed)]);
            return anExample(c,'0',at,zero,data);
        };
        let existence;
        if(forward){
            existence=w.cases(eq(fixed,'0'),[at],whenAtOmega,(c,nonzero,na)=>{
                const predecessor=c.mp(c.mp(c.spec(c.ax('.pred'),fixed),natOf(c,na)),nonzero);
                return c.choose(predecessor,'prior',[na],(d,h,na)=>{
                    const nb=omegaOf(d,right(d,h));
                    const data=d.step('.|2',[and(d,nb,left(d,h))],[oneOff(fixed,'prior')]);
                    return anExample(d,'prior',na,larger(d,'prior',nb),data);
                });
            });
        }else{
            const variants=unionMember(w,fixed,omega,singleton(omega),at);
            existence=disjunction(w,mem(fixed,omega),mem(fixed,singleton(omega)),variants,[at],(c,nb,at)=>{
                const na=omegaOf(c,c.mp(c.spec(c.ax('apn2'),fixed),natOf(c,nb)));
                const data=c.step('.|2',[and(c,nb,c.ax('a7',s(fixed)))],[oneOff(s(fixed),fixed)]);
                return anExample(c,s(fixed),at,na,data);
            },(c,h,at)=>whenAtOmega(c,sameSingleton(c,fixed,omega,h),at));
        }

        const unique=forall(w,y,[at],(c,at)=>forall(c,'fresh',[at],(d,at)=>
            assume(d,conj(property(y),property('fresh')),[at],(e,both,at)=>{
                const first=left(e,both),second=right(e,both);
                const get=(value,fact)=>{
                    const n=left(e,fact), r=right(e,fact);
                    const args=forward?[fixed,value,at,n]:[value,fixed,n,at];
                    return from(e,characterize(e,...args),r);
                };
                const sides=value=>forward?[fixed,value]:[value,fixed];
                const [a,b]=sides(y),[c,d]=sides('fresh');
                const matchA=get(y,first), matchB=get('fresh',second);
                const same=eq(y,'fresh');
                function compare(k,h,firstZero,secondZero){
                    if(firstZero===secondZero){
                        if(forward&&firstZero) return k.join(right(k,h[0]),k.rev(right(k,h[1])));
                        if(forward){
                            const equal=k.join(k.rev(right(k,h[0])),right(k,h[1]));
                            return k.mp(k.inject(y,'fresh'),equal);
                        }
                        const pick=firstZero?left:right;
                        return k.join(pick(k,h[0]),k.rev(pick(k,h[1])));
                    }
                    const base=firstZero?h[0]:h[1], ordinary=firstZero?h[1]:h[0];
                    if(forward){
                        const value=firstZero?'fresh':y;
                        const clash=k.join(k.rev(right(k,ordinary)),left(k,base));
                        return absurd(k,clash,noZero(k,value),same);
                    }
                    const member=k.change(right(k,base),left(k,ordinary),1);
                    return absurd(k,member,k.transport(noSelfOmega),same);
                }
                function compareSecond(branch,h,other,firstZero){
                    return disjunction(branch,oneOff(c,d),shifted(c,d),other,[h],
                        (f,j,i)=>compare(f,[i,j],firstZero,true),
                        (f,j,i)=>compare(f,[i,j],firstZero,false));
                }
                return disjunction(e,oneOff(a,b),shifted(a,b),matchA,[matchB],
                    (f,h,k)=>compareSecond(f,h,k,true),
                    (f,h,k)=>compareSecond(f,h,k,false));
            })));
        return exactlyOne(w,fixed,y,existence,unique,direction);
    }));
}

function omegaBijection(root,mark){
    mark('写出关系图','把 0 配给 ω，把 S(b) 配给 b。用分离从乘积中取出这些有序对。');
    const characterize=characterizeGraph(root);
    const antiSelf=noSelf(root,omega);
    mark('验证两个方向都恰有一个对应值','分别检查零和后继。用后继单射排除两个后继配给同一个值的歧义，用 ω∉ω 区分 ω 与原来的自然数。');
    const forward=domains(root,characterize,antiSelf,'forward');
    const backward=domains(root,characterize,antiSelf,'backward');
    const goal=spec(root,root.ax('dEquiv'),omega,enlarged);
    const body=parser.stringifyTight(root.body(goal).nodes[1].nodes[1]);
    return to(root,goal,root.exists('r',body,graph,and(root,forward,backward)));
}

function cantor(root,mark){
    const power='Pow(omega)', relation='relation';
    const equivalent='Equiv(omega,'+power+')', falsehood=neg(eq('{}','{}'));
    const edge=(x,y)=>'Rel('+x+','+relation+','+y+')';
    const image=(x,y)=>conj(mem(y,power),edge(x,y));
    const preimage=(x,y)=>conj(mem(x,omega),edge(x,y));
    const missed=(x)=>all('value',implies(image(x,'value'),neg(mem(x,'value'))));
    const diagonal='{row@omega|'+par(missed('row'))+'}';
    mark('按像集定义对角线集合','从 ω 中取出所有不属于自己像集的下标。分离式限定像必须是 ω 的子集。');
    const contradiction=assume(root,equivalent,[],(w,h)=>{
        const definition=spec(w,w.ax('dEquiv'),omega,power);
        return w.choose(from(w,definition,h),relation,[],(b,bijection)=>{
            const law=forall(b,'row',[],u=>u.ax('d{@|}','row',omega,missed('row')));
            const upper=forall(b,'k',[law],(u,law)=>
                assume(u,mem('k',diagonal),[law],(c,h,law)=>left(c,from(c,c.spec(law,'k'),h))));
            const subset=to(b,b.ax('d<',diagonal,'k',omega),upper);
            const inPower=to(b,b.ax('dPow',diagonal,omega),subset);
            const pre=b.mp(b.spec(right(b,bijection),diagonal),inPower);
            const preDefinition=b.ax('dE!','x','other',preimage('x',diagonal));
            const exists=left(b,from(b,preDefinition,pre));
            mark('在对角线的原像处得到矛盾','任取映到对角线集合的下标。若它属于该集合，分离条件会排除它。若它不属于，像的唯一性又会让它满足分离条件。');
            return b.choose(exists,'t',[inPower,law,left(b,bijection)],(c,h,inPower,law,forward)=>{
                const t='t',inDiagonal=mem(t,diagonal),at=and(c,inPower,right(c,h));
                const domain=left(c,h),membership=c.spec(law,t);
                const opposite=assume(c,inDiagonal,[membership,at],(d,h,membership,at)=>
                    d.mp(d.spec(right(d,from(d,membership,h)),diagonal),at));
                const absent=c.step('.m1',[c.step('<.a30',[opposite]),c.ax('.ne',inDiagonal)]);
                const only=c.mp(c.spec(forward,t),domain);
                const unique=right(c,from(c,c.ax('dE!','y','other',image(t,'y')),only));
                const confirm=forall(c,'value',[unique,absent,at],(u,unique,absent,at)=>
                    assume(u,image(t,'value'),[unique,absent,at],(d,h,unique,absent,at)=>{
                        const same=d.mp(spec(d,unique,diagonal,'value'),and(d,at,h));
                        return d.change(same,absent,1);
                    }));
                return absurd(c,to(c,membership,and(c,domain,confirm)),absent,falsehood);
            });
        });
    });
    return root.contra(contradiction,root.mp(root.ax('.ni',eq('{}','{}')),root.ax('a7','{}')));
}

export function infinitySketch(q){
    const recipe=q.sourceLine===668?successorTower:q.sourceLine===653?cantor:q.sourceLine===649?omegaBijection:null;
    if(!recipe) return null;
    const packs=['.prop','.1st'];
    if(q.sourceLine!==653) packs.push('peano');
    if(q.sourceLine===649) packs.push('kit+*','dSd0');
    const extra=q.sourceLine===668?['.()1','.()2','.arepl']:q.sourceLine===649?['.Xi','.Pr1','.Pr2','.areg']:[];
    const {root,fs,steps,mark,sections}=classicWorksheet(q,packs,extra);
    recipe(root,mark);
    if(!ast.equal(fs.propositions.at(-1)?.value,parser.parse(q.target))) throw Error('Wrong infinity conclusion: '+q.sourceLine);
    return {packs,steps,sections};
}
