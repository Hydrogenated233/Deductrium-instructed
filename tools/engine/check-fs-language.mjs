// Pure mathematical API, no workbench, save data or command parser.
import assert from 'node:assert/strict';
import {initFormalSystem} from '../../guided/engine/fs/initial.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
const parser=new ASTParser();
const parse=s=>parser.parse(s);
const fresh=()=>{
    const {fs}=initFormalSystem(true);
    fs.fastmetarules='cvuqe><:#zZQR';
    return fs;
};
const apply=(fs,deductionIdx,args=[],conditionIdxs=[])=>fs.deduct({
    deductionIdx,conditionIdxs,replaceValues:args.map(parse)
});
const constant=(fs,name)=>fs.metaNewConstant([name,'x','x=x'].map(parse),'test*');
const predicate=(fs,name)=>fs.metaNewVerb([parse(name),parse('x=x'),[parse('x')]],'test*');
const signature=fs=>structuredClone([fs.consts,fs.fns,fs.verbs,Object.keys(fs.deductions),
    fs.parsedRules,fs.checkingBinders,fs.propositions,fs.fastmetarules]);
function rejectsWithoutMutation(fs,action,pattern){
    const before=signature(fs);
    assert.throws(action,pattern);
    assert.deepStrictEqual(signature(fs),before);
}
function identity(fs,x){
    apply(fs,'a4',[x,x+'='+x,x]);
    apply(fs,'va7',[x,x]);
    apply(fs,'mp',[],[0,1]);
    fs.addMacro('self','test*');
    fs.removePropositions();
}

// Definitions depend on symbols even without a direct call to dcfoo.
{
    const fs=fresh();
    constant(fs,'foo');
    fs.metaNewConstant(['bar','x','x=foo'].map(parse),'test*');
    rejectsWithoutMutation(fs,()=>fs.removeDeduction('dcfoo'),/dcbar/);
    fs.removeDeduction('dcbar');
    fs.removeDeduction('dcfoo');
    fs.addHypothese(parse('Vfoo:foo=foo'));
}

// Defining a symbol in a separate proof system must not change this one.
{
    const a=fresh();
    constant(a,'koi');
    const b=fresh();
    assert.notEqual(a.assert,b.assert);
    assert.throws(()=>a.addHypothese(parse('Vkoi:koi=koi')),/常数/);
    b.addHypothese(parse('Vkoi:koi=koi'));
    predicate(b,'wet');
    assert.throws(()=>apply(b,'a7',['wet(x)']),/谓词/);
    apply(a,'a7',['wet(x)']);
}

// The conclusion alone does not reveal the intermediate binder.
for(const x of ['$z','koi']){
    const fs=fresh();
    identity(fs,x);
    if(x==='$z')apply(fs,'self',['koi']);
    rejectsWithoutMutation(fs,()=>constant(fs,'koi'),/常数/);
    constant(fs,'fresh');
    apply(fs,'self',x==='$z'?['koi']:[]);
    assert.equal(parser.stringifyTight(fs.propositions.at(-1).value),'koi=koi');
}
{
    const fs=fresh();
    identity(fs,'$z');
    constant(fs,'koi');
    assert.throws(()=>apply(fs,'self',['koi']),/常数/);
    apply(fs,'self',['z']);
    apply(fs,'a7',['koi']);
}
{
    const fs=fresh();
    predicate(fs,'wet');
    apply(fs,'a1',['wet(fin(x))','B']);
    rejectsWithoutMutation(fs,()=>predicate(fs,'fin'),/谓词/);
    fs.removePropositions();
    predicate(fs,'fin');
    for(const argument of ['fin(x)','g(fin(x))']){
        assert.throws(()=>apply(fs,'a1',['wet('+argument+')','B']),/谓词/);
    }
    for(const quantifier of ['V','E','E!']){
        const formula=quantifier+'x:x=x';
        assert.throws(()=>fs.addHypothese(parse('wet('+formula+')')),/量词/);
        assert.throws(()=>apply(fs,'a7',[formula]),/量词/);
        fs.addHypothese(parse(formula));
    }
    assert.throws(()=>fs.addHypothese(parse('wet(V0:0=0)')),/量词/);
    fs.addHypothese(parse('wet({x@t|Vy:x=y})'));
    apply(fs,'a1',['wet(g(x))','B']);
}
console.log('FormalSystem: separate signatures, fixed and parametric macro binders, nested predicate arguments and failed definition rollback passed.');
