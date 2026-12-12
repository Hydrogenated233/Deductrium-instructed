import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {classicWorksheet} from './classic-arithmetic.mjs';

const parser=new ASTParser(),ast=new ASTMgr();
const forward=(w,iff,fact)=>w.step('<<.<>1',[iff,fact]);
const backward=(w,iff,fact)=>w.step('<<.<>2',[iff,fact]);
const and=(w,left,right)=>w.step('.&',[left,right]);

function predecessor(root){
    const all=root.nested('v','x'),membership='x@(N\\{0})';
    const w=all.nested('c',membership),h=all.ax('.i',membership);
    const sep=w.ax('d\\','N','x','{0}');
    const inside=w.change(sep,h);
    const pair=forward(w,w.ax('d{@|}','x','N','~(x@{0})'),inside);
    const nx=w.step('.&1',[pair]),outside=w.step('.&2',[pair]);
    const singleton=w.step('<.<>2',[w.ax('d{.}','x','0')]);
    const nonzero=w.mp(w.step('<.a30',[singleton]),outside);
    const some=w.mp(w.mp(w.spec(w.ax('.pred'),'x'),nx),nonzero);
    return w.choose(some,'y',[],(inner,hy)=>inner.exists('y','x=S(y)','y',inner.step('.&1',[hy])));
}

function secondCoordinate(root){
    const all=root.nested('v','x'),p='x@(NX{0,1})';
    const w=all.nested('c',p),inProduct=all.ax('.i',p);
    const coords=forward(w,w.ax('.X','x','N','{0,1}'),inProduct);
    const second=w.step('.&2',[w.step('.&2',[coords])]);
    return forward(w,w.ax('d{..}','Pr2(x)','0','1'),second);
}

function emptyWitness(w){
    const claim='z={}|Ey:(y@{}&z=yU{y})';
    const never=w.step('.Vcn',[w.ax('d{}')],['z']);
    const vacuous=w.step('v.>FU',[never],[claim]);
    return w.exists('x','Vz:(z@x>(z={}|Ey:(y@x&z=yU{y})))','{}',vacuous);
}

// On each singleton there is exactly one possible partner. Its membership
// proves uniqueness independently of how the graph of the relation is encoded.
function singletonBijection(root){
    const w=root.nested('v','a').nested('v','b'),graph='{(a,b)}',point='(a,b)';
    const self=w.ax('a7',point);
    const member=backward(w,w.ax('d{.}',point,point),self);
    const relates=w.spec(w.spec(w.spec(w.ax('dRel'),'a'),'b'),graph);
    const pairEntry=w.exists('f','f@'+graph+'&f=(a,b)',point,and(w,member,self));
    const base=backward(w,relates,pairEntry);
    function direction(reverse){
        const t=reverse?'y':'x',partner=reverse?'x':'y',source=reverse?'b':'a',dest=reverse?'a':'b';
        const relation=k=>reverse?'Rel('+k+','+graph+',y)':'Rel(x,'+graph+','+k+')';
        const predicate=k=>k+'@{'+dest+'}&'+relation(k);
        const all=w.nested('v',t),inSet=t+'@{'+source+'}';
        const local=all.nested('c',inSet),h=all.ax('.i',inSet);
        const equal=local.rev(forward(local,local.ax('d{.}',t,source),h));
        const rel=local.change(equal,all.lift(w.lift(base,'v',t),'c',inSet),reverse?2:1);
        const entry=backward(local,local.ax('d{.}',dest,dest),local.ax('a7',dest));
        const exists=local.exists(partner,predicate(partner),dest,and(local,entry,rel));
        const other='#other',bind=local.nested('v',partner).nested('v',other);
        const both='('+predicate(partner)+')&('+predicate(other)+')';
        const u=bind.nested('c',both),pair=bind.ax('.i',both);
        const equalToDest=(name,half)=>forward(u,u.ax('d{.}',name,dest),u.step('.&1',[u.step(half,[pair])]));
        const unique=u.join(equalToDest(partner,'.&1'),u.rev(equalToDest(other,'.&2')));
        return backward(local,local.ax('dE!',partner,other,predicate(partner)),and(local,exists,unique));
    }
    const conditions=and(w,direction(false),direction(true));
    const body='(Vx:(x@{a}>E!y:(y@{b}&Rel(x,r,y))))&(Vy:(y@{b}>E!x:(x@{a}&Rel(x,r,y))))';
    const witness=w.exists('r',body,graph,conditions);
    return backward(w,w.spec(w.spec(w.ax('dEquiv'),'{a}'),'{b}'),witness);
}
const applications={
    566:[predecessor,['.pred']],567:[secondCoordinate,['.X']],671:[emptyWitness,[]],
    1719:[singletonBijection,[]]
};
export function setApplication(q){
    const recipe=applications[q.sourceLine];
    if(!recipe)return null;
    const packs=['.prop','.1st'],[build,rules]=recipe;
    const {root,fs,steps}=classicWorksheet(q,packs,rules);
    const last=build(root);
    if(!ast.equal(fs.propositions[last].value,parser.parse(q.target)))throw Error('结论不符 '+q.sourceLine+' '+parser.stringifyTight(fs.propositions[last].value));
    return {steps,packs};
}
