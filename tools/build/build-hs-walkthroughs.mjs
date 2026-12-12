// Rebuild the classroom examples and replay every displayed command under its
// exercise's survival permissions. Each worksheet starts with an empty table.
import assert from 'node:assert/strict';
import {readFile,writeFile} from 'node:fs/promises';
import {HSLayer} from '../../guided/engine/v2/hs/main.js';
import {HilbertSystem} from '../../guided/engine/v2/hs/core/core.js';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';
import {initialCreativeRules} from '../../guided/engine/v2/hs/core/initial.js';
import {getSurvivalRules} from '../../guided/engine/v2/hs/rewards.js';
import {SurvivalAccess} from '../../guided/engine/v2/hs/access.js';
import {translateClassicFormula} from '../../guided/engine/hs/hs-import-classic.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {toolsFor} from '../fixtures/proof-fixture-tools.mjs';
import {walkthroughPacksFor} from '../../guided/content/logic/theorem-packs.mjs';

const read=async path=>JSON.parse(await readFile(new URL(path,import.meta.url),'utf8'));
const [catalog,targets,examples]=await Promise.all(['../../guided/data/catalog.json','../../guided/data/hs-targets-v2.json','../../guided/data/milestones.json'].map(read));
const parser=new HSParser(),old=new ASTParser();
function layer(rules){
  const l=Object.create(HSLayer.prototype);
  Object.assign(l,{hilbertSystem:new HilbertSystem(),ruleList:[],ruleListView:{idCounter:1}});
  l.addRules(rules,{refresh:false});
  return l;
}
const upstream=layer(initialCreativeRules).hilbertSystem;
const recipes={
  37:'a1 A A;a1 A (A→A);a2 A (A→A) A;mp 3 2;mp 4 1',
  82:'a1 $0 $0;a1 $0 ($0→$0);a2 $0 ($0→$0) $0;mp 3 2;mp 4 1',
  335:'a6 (∀x:$1) x',
  363:'a4 $0 $1 $0',
  393:'hyp ∀x:∀y:f(x)=f(y);<a4 1 #t;<a4 2 $x;<a4 2 $y;.=s 3;<a8 4 f($x)=# #;mp 6 5',
  397:'hyp #nf($2,$0);cond ∀$0:($1→$2);cond ∃$0:$1;.setEe 2 3;cd 0;cond ((∃$0:$1)→$2);var $0;cond $1;.setEi $1 $0 $0;mp 8 7;mp 5 9;cd 0;.<> 4 10',
  398:'hyp #nf($2,$0);cond ∀$0:($1∨$2);cond ¬$2;var $0;<a4 2 $0;mcpt ($1∨$2)→¬$2→$1;mp 6 5;mp 7 3;cd 2;mcpt (¬$2→∀$0:$1)→((∀$0:$1)∨$2);mp 9 8;cd 0;cond ((∀$0:$1)∨$2);var $0;a4 $0 $1 $0;mcpt ((∀$0:$1)→$1)→(((∀$0:$1)∨$2)→($1∨$2));mp 14 13;mp 15 11;cd 0;.<> 10 16',
  437:'.i (∀$0:($1∧$2));cv./\\1 1;cv./\\2 1;c./\\ 2 3;.i ((∀$0:$1)∧(∀$0:$2));c./\\1 5;c./\\2 5;cv./\\ 6 7;.<> 4 8',
  443:'aext',
  515:'d{.} a b',
  564:'.Pr1 x y;.=s 1',
  575:'hyp $x∈ℕ;hyp $y∈ℕ;hyp $z∈ℕ;.Zr 1 2 3',
  609:'.pn2',
  682:'hyp $a1↔$a2;hyp $b1↔$b2;.<>r> 1 2',
  707:'apn3;<a4 1 0;d1;.=s 3;<a8 4 ¬#=0 #;mp 5 2',
  728:'var y;.0+ y',
  739:'var #t;cond #t∈ℕ;d+1 #t;mp 3 2;apn1;./\\ 5 4;.setEi (z∈ℕ∧#t+z=#t) z 0;mp 7 6;d<=;<a4 9 #t;<a4 10 #t;mp 11 2;mp 12 2;<<.<>2 13 8;cd 0;<a4 14 $x',
  763:'.-13*+23',
  772:compositeFour(),
};

// Give both witnesses in dPrime, proving the two inequalities by stripping
// matching successors. All rewrites cite a proved equality and its context.
function compositeFour(){
  const commands=[];let line=0;
  const step=(...args)=>{commands.push(args.join(' '));return ++line;};
  const mp=(a,b)=>step('mp',a,b);
  const rewrite=(e,p,context)=>mp(step('<a8',e,context,'#'),p);
  const exists=(body,v,value,p)=>mp(step('.setEi','('+body+')',v,value),p);
  const n2=step('.2@N'),product=step('.2*2');
  function unequal(a,b){
    let current=step('cond',a+'='+b);
    while(a&&b){
      current=rewrite(step('d'+a),current,'#='+b);
      current=rewrite(step('d'+b),current,'S('+(a-1)+')=#');
      current=mp(step('.=Se',a-1,b-1),current);
      a--;b--;
    }
    if(b){current=step('.=s',current);a=b;}
    current=rewrite(step('d'+a),current,'#=0');
    commands.push('cd 0');
    const notZero=step('<a4',step('apn3'),a-1);
    return mp(step('<.a30',current),notZero);
  }
  const notOne=unequal(2,1),notFour=unequal(2,4);
  const witness=exists('y∈ℕ∧2*y=4','y',2,step('./\\',n2,product));
  const body='x∈ℕ∧¬x=1∧¬x=4∧∃y:(y∈ℕ∧x*y=4)';
  const pair=step('./\\',step('./\\',step('./\\',n2,notOne),notFour),witness);
  const divisor=exists(body,'x',2,pair);
  const def=step('<a4',step('dPrime'),4),h=step('cond','Prime(4)');
  const noDivisor=step('./\\2',step('<<.<>1',def,h));
  commands.push('cd 0');
  mp(step('<.a30',noDivisor),mp(step('.ni','(∃x:('+body+'))'),divisor));
  return commands.join(';');
}
const lemmaTitles={
  '.Pr1':'从有序对取回第一坐标','.Pr2':'从有序对取回第二坐标','.setPair1':'有序对相等时，第一坐标相等','.setPair2':'有序对相等时，第二坐标相等',
  '.Xi':'数对属于笛卡尔积','.setXi':'用两个成员构造笛卡尔积中的数对','.setUnordered2':'无序对中消去共同元素',
  '.setCases':'分两种情况使用析取','.setEi':'用满足条件的项引入存在量词','.setEe':'从存在式推出与所选对象无关的结论',
  '.=s':'调换等号两端','.pn2':'证明 ω 对后继封闭','.0+':'用归纳证明左边加零','.Zr':'给代表元的两个坐标加同一个数',
  '.setZShift':'逐个比较两个等价类的成员','.-13*+23':'按整数代表元计算乘积',
  '.setXe':'从笛卡尔积的定义取出两个坐标','.Xe':'取出坐标各自的成员资格',
  '.setAddSwap':'用交换律重排交叉和','.setShiftBalance':'在交叉和的两边消去同一个加数'
};
function writeFormulaStep(rule,conditions,values){
  return [rule,...conditions.map(i=>i+1),...values.map(v=>translateClassicFormula(old.parse(v)))].join(' ');
}
function build(q){
  const n=q.sourceLine,goal=targets[n],rewardIds=new Set([...toolsFor(q),...walkthroughPacksFor(q)]);
  const access=new SurvivalAccess(rewardIds),l=layer(getSurvivalRules(rewardIds,new Map())),hs=l.hilbertSystem;
  const requirements=new Map();
  const need=(...alternatives)=>requirements.set(alternatives.slice().sort().join(' '),alternatives);
  access.require=function(feature,...alternatives){
    SurvivalAccess.prototype.require.call(this,feature,...alternatives);
    need(...alternatives);
  };
  const sheets=[],names=new Map();
  function compileRule(node){
    if(node.nodes?.length){node.nodes.forEach(compileRule);return;}
    const name=node.name;
    if(name==='#')return;
    try{access.checkRuleName(node,hs);if(!hs.getD(node).error)return;}catch{}
    if(names.has(name)){node.name=names.get(name);return;}
    const rule=upstream.getD(node);
    if(rule.error||!rule.step?.length)throw Error('缺少可重建的规则 '+name);
    const alias='lemma'+n+'x'+(names.size+1);
    names.set(name,alias);
    const ctx=hs.saveContext();
    hs.loadContext(hs.createEmptyContext());
    try{
      const commands=upstream.genCmd(rule.step);
      addSheet(lemmaTitles[name]||'引理 '+name,[...commands,'m '+alias],rule.toString());
      const result=hs.rules.get(alias);
      assert(result&&!result.error);
      assert(parser.parse(result.toString(),'rule').equal(parser.parse(rule.toString(),'rule')),name+' 录制结果');
    }finally{hs.loadContext(ctx);}
    node.name=alias;
  }
  function addSheet(title,inputs,statement){
    const commands=[],results=[];
    for(let input of inputs){
      try{
        const cmd=parser.parse(input,'cmd');
        if(cmd.name==='d'){
          const name=cmd.nodes[0],start=name.start,end=name.end;
          compileRule(name);
          input=(input.slice(0,start)+name.toString()+input.slice(end)).replace(/^d\s+/,'');
          access.checkRuleName(name,hs);
          const rule=hs.getD(name);
          access.checkScope(hs.activeProp,rule);
          for(let parent=hs.activeProp;parent;parent=parent.parent){
            if(parent.from.type==='v'&&(rule.step?.length||rule.conditions.length))need('mcvt','mvt','met');
          }
        }else access.checkCommand(cmd.name);
        hs.fromCmd([parser.parse(input,'cmd')]);
        commands.push(input);
        if(cmd.name==='m')results.push('录得规则　'+hs.rules.get(cmd.nodes[0].name));
        else if(cmd.name==='cd'||cmd.name==='pop')results.push(hs.activeProp?'回到第 '+hs.activeProp.id+' 行的范围':'回到表的最外层');
        else{
          const last=hs.getP('-1');
          results.push('第 '+last.id+' 行　'+last.ast);
        }
      }catch(e){throw Error(input+' — '+(e.message||e.type||e),{cause:e});}
    }
    sheets.push({title,...(statement?{statement}:{}),commands,results});
  }
  let body=recipes[n]?.split(';');
  if(!body){
    const header=goal.includes('⊢')?parser.parse(goal,'rule').nodes.slice(0,-1).map(ast=>'hyp '+ast):[];
    body=[...header,...examples[n].map(([r,c,v])=>writeFormulaStep(r,c,v))];
  }
  if(goal.includes('⊢'))body.push(n===82?'m identity':'m result'+n);
  addSheet('完成本题',body);
  if(goal.includes('⊢'))assert(l.checkRuleGate(parser.parse(goal,'rule')),n+' 规则验收');
  else{
    l.sheetGui={sheets:[{ctx:hs.saveContext()}],saveCurrentSheet(){}};
    assert(l.checkPropGate(parser.parse(goal,'wff')),n+' 命题验收');
  }
  if(requirements.size)sheets[0].tools=[...requirements.values()];
  return sheets;
}
const result={},fail=[];
for(const key of Object.keys(examples)){
  if(process.env.LESSON_LINE&&Number(key)!==Number(process.env.LESSON_LINE))continue;
  try{
    result[key]=build(catalog.find(q=>q.sourceLine===Number(key)));
    console.log(key,result[key].length,result[key].reduce((a,s)=>a+s.commands.length,0));
  }catch(e){fail.push(key);console.error(key,e.message,JSON.stringify(e.cause?.cause??'').slice(0,500));}
}
if(fail.length)process.exitCode=1;
else if(!process.env.LESSON_LINE){
  const url=new URL('../../guided/content/proof-walkthroughs.json',import.meta.url);
  if(process.argv.includes('--write'))await writeFile(url,JSON.stringify(result)+'\n');
  else assert.deepEqual(await read('../../guided/content/proof-walkthroughs.json'),result);
}
