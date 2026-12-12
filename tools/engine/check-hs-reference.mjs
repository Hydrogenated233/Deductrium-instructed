import assert from 'node:assert/strict';
import {metatheorems} from '../../guided/content/logic/metatheorems.mjs';
import {fsReference} from '../../guided/content/reference/reference-fs.mjs';
import {initialCreativeRules} from '../../guided/engine/v2/hs/core/initial.js';
import {HilbertSystem} from '../../guided/engine/v2/hs/core/core.js';
import {HSLayer} from '../../guided/engine/v2/hs/main.js';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';

const hs=new HilbertSystem(),parser=new HSParser();
const layer=Object.assign(Object.create(HSLayer.prototype),{hilbertSystem:hs,ruleList:[],ruleListView:{idCounter:1}});
layer.addRules(initialCreativeRules,{refresh:false});
const cards=[...metatheorems,...fsReference];
const cases=[
  ['cdt','hyp H→(A→B);hyp H→A','cmp 1 2','H→B'],
  ['dt','hyp A','>joinand 1 B','B→(A∧B)'],
  ['idt','hyp P','<a1 1 Q','Q→P'],
  ['cmt','hyp A','mp(a1) 1 B','B→A'],
  ['cpt','','mcpt (P∧Q)→P','(P∧Q)→P'],
  ['q','','va1 x P Q','∀x:(P→(Q→P))'],
  ['cvt','hyp ∀x:(P(x)→Q(x));hyp ∀x:P(x)','vmp 1 2','∀x:Q(x)'],
  ['vt','hyp y=y','u<a1 1 x (x=x)','∀x:((x=x)→y=y)'],
  ['et','hyp ∃x:(P(x)∧Q(x))','e./\\1 1','∃x:P(x)'],
  ['ifft','hyp A↔B','msbt> 1 (A→A) {2}','(A→A)↔(A→B)'],
  ['mcnt','','mcnt (∀x:∀y:x=y) {y,x}','(∀x:∀y:x=y)↔(∀y:∀x:y=x)'],
  ['msbt>','hyp a=b','msbt> 1 (a=a) {2}','a=a↔a=b'],
  ['.1st','hyp ∀x:x=a','.\\acn 1 y','∀y:y=a'],
];
const run=commands=>hs.fromCmd(parser.parse(commands,'cmds').nodes);
run('hyp $0;hyp $1;./\\ 1 2;m joinand');
for(const [id,setup,example,expected] of cases){
  assert(cards.find(card=>card.id===id)?.example.includes(example),id+' 卡片缺少核过的示例');
  hs.loadContext(hs.createEmptyContext());
  if(setup)run(setup);
  run(example);
  assert(hs.getP('-1').ast.equal(parser.parse(expected,'wff')),id+' 例子的实际结论不同');
}
console.log('元定理与定理包速查中的 '+cases.length+' 条示例已逐条重放。');
