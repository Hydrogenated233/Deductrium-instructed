// Run with node tools/engine/check-fs-scope.mjs. No workbench or save required.
import assert from 'node:assert/strict';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {initFormalSystem} from '../../guided/engine/fs/initial.js';

const parser=new ASTParser();
const parse=s=>parser.parse(s);
const {fs}=initFormalSystem(true);
fs.fastmetarules='cvuqe><:#zZQR';
function derive(deductionIdx,args=[],conditionIdxs=[]){
    const i=fs.deduct({deductionIdx,conditionIdxs,replaceValues:args.map(parse)});
    return parser.stringifyTight(fs.propositions[i].value);
}
const hyp=s=>fs.addHypothese(parse(s));
function reject(action,reason){
    const n=fs.propositions.length;
    assert.throws(action,reason);
    assert.equal(fs.propositions.length,n);
}

// Scope differs on the two sides of a comprehension, in either reading order.
assert.equal(derive('a4',['x','{x|x@x}=x','y']),'(Vx:({x|x@x}=x))>({x|x@y}=y)');
assert.equal(derive('a8',['x','y','{x@x|x=x}=z','-1']),'(x=y)>(({x@x|(x=x)}=z)>({x@y|(x=x)}=z))');
for(const body of ['(x=z)&(Vy:x=y)','(Vy:x=y)&(x=z)','{x|y@z}=x','{y@z|x=y}=x']){
    reject(()=>hyp('#crp('+body+',x,y)'),/约束/);
    reject(()=>derive('a4',['x',body,'y']),/约束/);
}
hyp('#crp((x=z)&(Vy:x=y),x,y,1)');
reject(()=>hyp('#crp((x=z)&(Vy:x=y),x,y,-1)'),/约束/);
assert.equal(derive('a8',['x','y','x=x','-1']),'(x=y)>((x=x)>(x=y))');
assert.ok(derive('a8',['{t|t@a}','x','Va:{t|t@a}=z','1']).endsWith('>(Va:({t|t@a}=z)))'));
reject(()=>derive('a8',['{t|t@a}','x','Vx:{t|t@a}=z','0']),/约束/);
for(const n of ['abc','1.5','1e2','9007199254740993'])
    reject(()=>derive('a8',['x','y','x=x',n]),/整数/);

fs.removePropositions();
assert.deepEqual(fs.deductions['d()pr'].replaceNames,['$x','$y','$0']);
assert.deepEqual(fs.deductions.dsqrt.replaceNames,['$x']);
reject(()=>derive('d()pr',['x','y','xU(x,y)']),/自由出现/);
reject(()=>derive('d()pr',['x','y','S(y)']),/自由出现/);
hyp('Ex:Ey:(xU(x,y))=(x,y)');
reject(()=>derive('<d()pr',[],[0]),/自由出现/);
derive('d()pr',['u','v','xU(x,y)']);
derive('d()pr',['#x','#y','(x,y)']);
reject(()=>derive('d()pr',['#x','#y','(#x,y)']),/自由出现/);
reject(()=>derive('vdsqrt',['q','q']),/自由出现/);
reject(()=>derive('dsqrt',['sqrt(q)']),/自由出现/);
fs.removePropositions();
derive('vdsqrt',['t','t']);
for(const n of ['0r','4r'])assert.ok(derive('<a4',[n],[0]).includes('(q*q)@'+n));
fs.removePropositions();
derive('dsqrt',['$t']);
fs.addMacro('root','test*');
fs.removePropositions();
reject(()=>derive('root',['q']),/自由出现/);
derive('root',['4r']);

fs.removePropositions();
const define=(body,params=['x'])=>fs.metaNewFunction([parse('foo'),parse('y'),parse(body),params.map(parse)],'test*');
for(const body of ['(y=x)&(Ex:~(y=x))','{y|x@N}=y','{x@N|y=x}=y','E!x:y=x']){
    reject(()=>define(body),/约束/);
    assert.ok(!fs.fns.has('foo')&&!fs.deductions.dffoo);
}
reject(()=>define('y=x',['x','x']),/重名/);
define('(y=x)&(Et:~(y=t))');
assert.ok(derive('dffoo').includes('(Et:~(foo(x)=t))'));
fs.metaNewConstant(['bar','z','(z=z)&(Vz:z=z)'].map(parse),'test*');
assert.ok(derive('dcbar').endsWith('((bar=bar)&(Vz:(z=z)))'));
fs.metaNewVerb([parse('wet'),parse('x=z'),['x','z'].map(parse)],'test*');
hyp('wet(foo(x),S(x))');
for(const t of ['S(x,z)','foo(x,z)','Pr1(x,y)','sqrt(x,y)'])
    reject(()=>derive('a7',[t]),/参数/);
reject(()=>hyp('wet(x)'),/参数/);
for(const t of ['{x}','(x,y)']){
    reject(()=>derive('.i',[t]),/只能作为项/);
    derive('a7',[t]);
}
for(const t of ['A)','A,B','A>B)>&C','x:y'])reject(()=>parse(t),/语法错误/);
console.log('FS scope: definitions, captures, indexed substitution, macros and input grammar passed.');
