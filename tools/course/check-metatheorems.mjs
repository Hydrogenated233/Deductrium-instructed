import assert from 'node:assert/strict';
import {metatheorems} from '../../guided/content/logic/metatheorems.mjs';
import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {initFormalSystem} from '../../guided/engine/fs/initial.js';

const parser = new ASTParser();
const ast = new ASTMgr();
const parse = text => parser.parse(text);
const source = '元规则生成*';

// Each card gets its own workspace, with the mathematical tools available.
// Compare parsed sequents so different spacing and parentheses do not affect a test.
function workspace() {
  const kernel = initFormalSystem(true).fs;
  kernel.fastmetarules = 'c><:qvue';
  return kernel;
}
function expectRule(kernel, name, expected) {
  const rule = kernel.deductions[name];
  assert.ok(rule, 'Missing rule ' + name);
  assert.ok(ast.equal(rule.value, parse(expected)), name + ' gave ' + parser.stringify(rule.value) + ', expected ' + expected);
}

const cases = {
  cdt(k) {
    const name = k.metaConditionTheorem('mp',source);
    assert.equal(name,'cmp');
    expectRule(k,name,'($2>($0>$1)),($2>$0)⊢$2>$1');
  },
  dt(k) {
    k.addHypothese(parse('$0'));
    k.deduct({deductionIdx:'a1',conditionIdxs:[],replaceValues:[parse('$0'),parse('$1')]});
    k.deduct({deductionIdx:'mp',conditionIdxs:[1,0],replaceValues:[]});
    k.addMacro('keepH','录制定理*');
    k.removePropositions();
    k.deduct({deductionIdx:'>keepH',conditionIdxs:[],replaceValues:[parse('p'),parse('q')]});
    assert.ok(ast.equal(k.propositions.at(-1).value,parse('p>(q>p)')));
    k.removePropositions();
    k.addHypothese(parse('$0'));
    k.addHypothese(parse('$1'));
    k.deduct({deductionIdx:'.&',conditionIdxs:[0,1],replaceValues:[]});
    k.addMacro('joinand','录制定理*');
    k.removePropositions();
    const once = k.metaDeductTheorem('joinand',source);
    expectRule(k,once,'$0⊢$1>($0&$1)');
    expectRule(k,k.metaDeductTheorem(once,source),'⊢$0>($1>($0&$1))');
    assert.throws(()=>k.metaDeductTheorem('mp',source));
  },
  idt(k) {
    const name = k.metaInvDeductTheorem('a1',source);
    assert.equal(name,'<a1');
    expectRule(k,name,'$0⊢$1>$0');
    k.addHypothese(parse('p'));
    k.deduct({deductionIdx:name,conditionIdxs:[0],replaceValues:[parse('q')]});
    assert.ok(ast.equal(k.propositions.at(-1).value,parse('q>p')));
  },
  cmt(k) {
    const name = k.metaCombineTheorem(['a1'],'mp',source);
    assert.equal(name,':a1,mp');
    expectRule(k,name,'$00⊢$11>$00');
  },
  cpt(k) {
    const name = k.metaCompleteTheorem(parse('(p&q)>p'),'leftpart',source);
    expectRule(k,name,'⊢(p&q)>p');
    assert.throws(()=>k.metaCompleteTheorem(parse('p>q'),'nevertaut',source));
    assert.ok(!k.deductions.nevertaut);
  },
  q(k) {
    const name = k.metaQuantifyAxiomSchema('a1',source);
    assert.equal(name,'va1');
    expectRule(k,name,'⊢V$2:($0>($1>$0))');
    assert.throws(()=>k.metaQuantifyAxiomSchema('mp',source));
  },
  cvt(k) {
    const name = k.metaConditionUniversalTheorem('mp',source);
    assert.equal(name,'vmp');
    expectRule(k,name,'(V$2:($0>$1)),(V$2:$0)⊢V$2:$1');
  },
  vt(k) {
    const name = k.metaUniversalTheorem('<a1',source);
    assert.equal(name,'u<a1');
    expectRule(k,name,'#nf($0,$2)⊢V$2:($1>#nf($0,$2))');
  },
  et(k) {
    const example=metatheorems.find(card=>card.id==='et').example;
    assert.match(example,/hyp Vx:\(x@a>Ey:\(y@x&y@b\)\)\nd vce\.&1 0/);
    assert(!k.deductions['vce.&1']);
    k.addHypothese(parse('Vx:(x@a>Ey:(y@x&y@b))'));
    k.deduct({deductionIdx:'vce.&1',conditionIdxs:[0],replaceValues:[]});
    assert.ok(ast.equal(k.propositions.at(-1).value,parse('Vx:(x@a>Ey:y@x)')));
    k.removePropositions();
    const name = k.metaExistTheorem('.&1',source);
    assert.equal(name,'e.&1');
    expectRule(k,name,'(E$2:($0&$1))⊢E$2:$0');
    assert.throws(()=>k.metaExistTheorem('mp',source));
  },
  ifft(k) {
    const name = k.metaIffTheorem('d&',[parse('(p&q)>r'),parse('1')],'rewritten',source,false);
    expectRule(k,name,'⊢((p&q)>r)<>(~(p>~q)>r)');
  },
  c(k) {
    const name = k.metaNewConstant([parse('emptybox'),parse('x'),parse('Vy:~(y@x)')],source);
    assert.equal(name,'dcemptybox');
    expectRule(k,name,'⊢(Ex:(Vy:~(y@x)))>(Vy:~(y@emptybox))');
  },
  f(k) {
    const name = k.metaNewFunction([parse('sameval'),parse('y'),parse('y=x'),[parse('x')]],source);
    assert.equal(name,'dfsameval');
    expectRule(k,name,'⊢(Vx:(Ey:y=x))>(Vx:sameval(x)=x)');
  },
  prd(k) {
    const name = k.metaNewVerb([parse('apart'),parse('~(x=y)'),[parse('x'),parse('y')]],source);
    assert.equal(name,'dvapart');
    expectRule(k,name,'⊢Vy:Vx:(apart(x,y)<>~(x=y))');
  }
};

const ids = Object.keys(cases).sort();
assert.deepEqual(metatheorems.map(card=>card.id).sort(),ids);
assert.deepEqual(Object.keys(workspace().metaRules).sort(),ids);
for(const id of ids) {
  try {
    cases[id](workspace());
  } catch(error) {
    throw new Error('元规则 ' + id + ' 的教学示例未通过', {cause:error});
  }
}
console.log('通过 ' + ids.length + ' 项元规则教学示例。');
