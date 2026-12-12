import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {prepareClassicProof} from './classic-arithmetic.mjs';

const parser=new ASTParser(),ast=new ASTMgr();
const neg=formula=>'~('+formula+')';
const left=(w,h)=>w.step('.&1',[h]);
const right=(w,h)=>w.step('.&2',[h]);
const and=(w,a,b)=>w.step('.&',[a,b]);
const imply=(w,iff,h)=>w.mp(w.step('<.<>1',[iff]),h);
const reverse=(w,iff,h)=>w.mp(w.step('<.<>2',[iff]),h);
const explode=(w,yes,no,goal)=>w.step('.m',[yes,no],[goal]);

function noUniversalSet(root){
    const premise='Vx:x@y',goal='Vy:Vx:x@y';
    const w=root.nested('c',premise);
    const separation=w.ax('.asep','u','s','z','~(z@z)');
    const exists=w.spec(separation,'y');
    return w.choose(exists,'r',[root.ax('.i',premise)],(b,h,all)=>{
        const relation=b.spec(h,'r'),member=b.spec(all,'r'),self='r@r';
        return b.cases(self,[relation,member],(c,yes,relation)=>{
            return explode(c,yes,right(c,imply(c,relation,yes)),goal);
        },(c,no,relation,member)=>{
            return explode(c,reverse(c,relation,and(c,member,no)),no,goal);
        });
    });
}

function unequalUniverse(root){
    const x='x',all=root.nested('v',x),premise='Vy:x=y';
    const w=all.nested('c',premise),given=all.ax('.i',premise);
    const equality=w.join(w.rev(w.spec(given,'S(0)')),w.spec(given,'0'));
    const notEqual=all.spec(all.ax('apn3'),'0');
    const nonconstant=all.contra(equality,notEqual);
    const reflexivity=root.nested('v','y').ax('a7','y');
    return root.step('.>TF',[nonconstant,root.mp(root.ax('.ni','Vy:y=y'),reflexivity)]);
}

function noUniversalInequality(root){
    const premise='Vx:Vy:~(x=y)',w=root.nested('c',premise);
    const clash=w.spec(w.spec(root.ax('.i',premise),'t'),'t');
    return explode(w,w.ax('a7','t'),clash,'Vy:~(y=y)');
}

function intersectionExists(root){
    const w=root.nested('v','x').nested('v','y');
    const statement='Vz:(z@a<>(z@x&z@y))';
    const separation=w.ax('.asep','u','a','z','z@y');
    return imply(w,w.ax('dE','a',statement),w.spec(separation,'x'));
}

function nonemptyNotMember(root){
    const premise='Ex:x@a', universal=root.nested('v','a'),w=universal.nested('c',premise);
    return w.choose(universal.ax('.i',premise),'element',[],(b,h)=>{
        const m='a@{{},{}}',c=b.nested('c',m);
        const alternatives=imply(c,c.ax('d{..}','a','{}','{}'),b.ax('.i',m));
        const aEmpty=c.step('.|i',[alternatives]);
        const inEmpty=c.change(aEmpty,b.lift(h,'c',m),1);
        return b.contra(inEmpty,b.spec(b.ax('d{}'),'element'));
    });
}

function noSingletonLoop(root){
    const premise='a@{{a}}',w=root.nested('c',premise);
    const inSingleton=reverse(w,w.ax('d{.}','a','a'),w.ax('a7','a'));
    const eq='({a}={})',whenEmpty=w.nested('c',eq);
    const emptyMembership=whenEmpty.change(w.ax('.i',eq),w.lift(inSingleton,'c',eq),1);
    const notInEmpty=w.spec(w.ax('d{}'),'a');
    const nonempty=w.contra(emptyMembership,notInEmpty);
    const witness=w.mp(w.spec(w.ax('.areg'),'{a}'),nonempty);
    const singletonEq=imply(w,w.ax('d{.}','a','{a}'),root.ax('.i',premise));
    const selfMember=w.change(w.rev(singletonEq),inSingleton,1);
    const contradiction=w.choose(witness,'r',[inSingleton,selfMember],(b,h,inSingleton,selfMember)=>{
        const same=imply(b,b.ax('d{.}','r','a'),left(b,h));
        const inR=b.change(b.rev(same),selfMember,2);
        const intersection=reverse(b,b.ax('dI','a','r','{a}'),and(b,inR,inSingleton));
        return b.change(right(b,h),intersection,1);
    });
    return root.contra(contradiction,root.spec(root.ax('d{}'),'a'));
}

const recipes=new Map([
    [210,{recipe:root=>root.step('.t',[0,root.ax('.ne','$1')]),extra:['.ne','.t']}],
    [344,{recipe:noUniversalSet,packs:['.prop','.1st','aSep','dE','mvt','met'],extra:['.asep']}],
    [356,{recipe:unequalUniverse,packs:['.prop','.1st','peano','mvt']}],
    [359,{recipe:noUniversalInequality,packs:['.prop']}],
    [461,{recipe:intersectionExists,packs:['.prop','.1st'],extra:['.asep']}],
    [513,{recipe:nonemptyNotMember,packs:['.prop','.1st']}],
    [522,{recipe:noSingletonLoop,packs:['.prop','.1st'],extra:['.areg']}]
]);

export function quantifierSketch(q){
    const entry=recipes.get(q.sourceLine);
    if(!entry) return null;
    const {recipe,packs=[],extra=[]}=entry;
    const {root,fs,steps}=prepareClassicProof(q,packs,extra);
    const goal=parser.parse(q.target);
    if(q.kind==='d') goal.nodes[0].nodes.forEach(h=>fs.addHypothese(h));
    recipe(root);
    const target=q.kind==='d'?goal.nodes[1].nodes[0]:goal;
    if(!ast.equal(fs.propositions.at(-1)?.value,target)) throw Error('Wrong quantifier conclusion: '+q.sourceLine);
    return {packs,steps};
}
