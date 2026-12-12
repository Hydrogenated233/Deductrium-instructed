import assert from 'node:assert/strict';
import {openLegacyWorkspace} from '../../guided/engine/legacy-workspace.js';
import {createClassicMigration} from '../../guided/engine/hs/hs-import-classic.js';
import {BookHSLayer} from '../../guided/engine/hs/hs-notebook.js';
import {prepareDefinitions} from '../../guided/engine/hs/hs-definitions.js';
import {HilbertSystem} from '../../guided/engine/v2/hs/core/core.js';
import {initialCreativeRules,initialSurvivalRules} from '../../guided/engine/v2/hs/core/initial.js';
import {SurvivalAccess} from '../../guided/engine/v2/hs/access.js';
import {getSurvivalRules} from '../../guided/engine/v2/hs/rewards.js';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {readFile} from 'node:fs/promises';
import {bookProofTargets} from '../../guided/engine/hs/hs-book-targets.js';
import {courseDefinitionRules} from '../../guided/engine/hs/hs-course-definitions.js';
import {translateClassicFormula} from '../../guided/engine/hs/hs-import-classic.js';
const oldParser=new ASTParser(),parser=new HSParser(),old=text=>oldParser.parse(text);
const modern=(text,kind='wff')=>parser.parse(text,kind);
function fixture(restricted=false){
    const gui=openLegacyWorkspace(true),fs=gui.formalSystem,hs=new HilbertSystem();
    const sheetGui={sheets:[{}],activeIndex:0,saveCurrentSheet(){this.sheets[this.activeIndex].ctx=hs.saveContext();},
        addSheet(){this.sheets.push({});this.activeIndex=this.sheets.length-1;},render(){}};
    const layer=Object.assign(Object.create(BookHSLayer.prototype),{hilbertSystem:hs,sheetGui,
        survivalAccess:restricted?new SurvivalAccess(new Set()):null,
        ruleList:[],ruleListView:{idCounter:1,refresh(){}},propListView:{setData(){}}});
    layer.addRules(restricted?initialSurvivalRules:initialCreativeRules,{refresh:false});
    const migration=createClassicMigration(gui,layer);
    const deduce=(rule,args=[],premises=[])=>fs.deduct({deductionIdx:rule,conditionIdxs:premises,replaceValues:args.map(old)});
    return {gui,fs,hs,layer,migration,deduce};
}
{
    const map=JSON.parse(await readFile(new URL('../../guided/data/hs-targets-v2.json',import.meta.url),'utf8'));
    const book=bookProofTargets(map);
    assert.deepEqual(Object.keys(map).filter(k=>book[k]!==map[k]),['1732']);
    assert.throws(()=>modern(map[1732],'rule').nodes[0].checkWFF(),e=>e.type==='isNotWFF');
    const [guard,domain,target]=modern(book[1732],'rule').nodes;
    assert.equal(guard.toString(),'#nf($0,x)');
    domain.checkWFF();target.checkWFF();
}
{
    const {fs,hs,layer}=fixture(true);
    assert.equal(courseDefinitionRules(()=>false),'');
    for(const [reward,name] of [['dEquiv','dEquiv'],['dOrder','dWOrder']]){
        assert(!hs.rules.has(name));
        layer.addRules(courseDefinitionRules(id=>id===reward),{refresh:false});
        assert(hs.rules.get(name).conclusion.equal(modern(translateClassicFormula(fs.deductions[name].conclusion))));
    }
}
{
    const {hs,fs,layer,migration,deduce}=fixture();
    const target='#nf($1,y)⊢(∀x:$1)→∀y:∀x:$1',without=target.split('⊢')[1];
    deduce('a6',['Vx:$1','y']);
    assert.equal(migration.migrateCurrent('变量条件',target).status,'restored');
    assert.equal(hs.props[0].from.type,'a');
    assert.equal(layer.checkRuleGate(modern(target,'rule')),true);
    assert.equal(layer.checkPropGate(modern(without)),false);
    assert.equal(layer.checkRuleGate(modern('⊢'+without,'rule')),false);
    const oldRows=structuredClone(fs.propositions),prior=hs.saveContext();
    fs.propositions[0].value=old('(Vx:$1)>(Vy:Vx:$1)');
    assert.equal(migration.migrateCurrent('被删掉的条件',target).status,'preserved');
    assert.deepEqual(hs.props,prior.props);
    fs.propositions=oldRows;
}
{
    const {hs,fs,migration,deduce}=fixture();
    fs.addHypothese(old('Vx:Vy:x=y'));
    deduce('a4',['x','Vy:x=y','z']);
    deduce('mp',[],[1,0]);
    assert.equal(migration.migrateCurrent('合法代入').status,'restored');
    assert.equal(hs.props.at(-1).ast.toString(),'∀y:z=y');
    assert.throws(()=>deduce('a4',['x','Vy:x=y','y']));
    fs.propositions[1].from.replaceValues[2]=old('y');
    assert.equal(migration.migrateCurrent('捕获自由变量').status,'preserved');
}
{
    const {hs,fs,migration,deduce}=fixture();
    // Position 1 changes only the left occurrence, even for an unknown term.
    deduce('a8',['$0','$1','$0=$0','1']);
    assert.equal(migration.migrateCurrent('只换第一个位置').status,'restored');
    assert(hs.props.at(-1).ast.equal(modern('($0=$1)→(($0=$0)→($1=$0))')));
    fs.removePropositions();
    fs.addHypothese(old('(p+q)@N'));
    deduce('<.Eirp',['z','p+q'],[0]);
    assert.equal(migration.migrateCurrent('复合见证').status,'restored');
    assert(hs.props.at(-1).ast.equal(modern('∃z:z∈ℕ')));
}
{
    const {gui,fs,hs,migration,deduce}=fixture();
    fs.addDeduction('ReplaceAt',old('$0=$1,$2⊢#rp($2,$0,$1,$3)'),'测试*',[
        {deductionIdx:'<<a8',conditionIdxs:[0,1],replaceValues:[old('$3')]}
    ]);
    gui.deductions.push('ReplaceAt');
    assert.throws(()=>migration.useRule('ReplaceAt'),/#rp/);
    fs.addHypothese(old('a=b'));fs.addHypothese(old('a=a'));
    deduce('ReplaceAt',['1'],[0,1]);deduce('ReplaceAt',['2'],[0,1]);
    const result=migration.migrateCurrent('先换左边，再另起一行换右边');
    assert.equal(result.status,'restored',result.reason);
    assert(hs.props.some(p=>p.ast.equal(modern('b=a'))));
    assert(hs.props.at(-1).ast.equal(modern('a=b')));
    assert(!hs.rules.has('ReplaceAt'));
}
{
    const {gui,fs,hs,layer,migration,deduce}=fixture();
    function record(name,formula,steps){
        fs.addDeduction(name,old(formula),'测试*',steps);
        gui.deductions.push(name);
    }
    const wrong={deductionIdx:'a1',conditionIdxs:[],replaceValues:['$0','$0'].map(old)};
    record('BrokenIdentity','⊢$0>$0',[wrong]);
    record('NestedBroken','⊢$0>$0',[{deductionIdx:'BrokenIdentity',conditionIdxs:[],replaceValues:[old('$0')]}]);
    for(const name of ['BrokenIdentity','NestedBroken']){
        assert.throws(()=>migration.useRule(name),/末行/);
        assert.equal(hs.rules.has(name),false);
    }
    const checked=migration.useRule('dE!');
    assert(hs.rules.get(checked)?.step.length);
    assert.equal(hs.rules.get(checked).assertions.length,2);
    assert.notEqual(checked,'d\\e!');
    deduce('dE!',['x','y','x=z']);
    assert.equal(migration.migrateCurrent('唯一性').status,'restored');
    assert.equal(layer.checkPropGate(modern('∃!x:x=z↔((∃x:x=z)∧∀x:∀y:((x=z∧y=z)→x=y))')),true);
    assert.throws(()=>hs.fromCmd([modern(checked+' x (x=y) y','cmd')]));
    assert.throws(()=>hs.fromCmd([modern(checked+' x (x=z) x','cmd')]));
    assert.throws(()=>fixture(true).migration.useRule('dE!'));
}
{
    const {layer,hs,migration}=fixture(true);
    const earned=new Set(['dE!','dE','1st','neg','iff','andor','a7','a8']);
    layer.survivalAccess=new SurvivalAccess(earned);
    layer.addRules(getSurvivalRules(earned,hs.rules),{refresh:false});
    const alias=migration.useRule('dE!');
    assert(hs.genCmd(hs.rules.get(alias).step).length>100);
    assert(!hs.rules.has('.<>1'),'导入不应发放推理工具包');
}
{
    const {layer,hs}=fixture(),keep=new Set(hs.rules.keys());
    const rules=['Sound:A⊢A;d .i A;d mp 2 1','Unsound:⊢A;hyp A;d .i A;d mp 2 1',
        'Depends:⊢A;d Unsound','Smuggled:⊢A;hyp A;d a1 A A;m Extra',
        'Freed:⊢A→∀x:A;hyp #nf(A,x);d a6 A x'];
    layer.addRules(rules.join('\n'),{keepRules:keep,refresh:false});
    assert(!hs.rules.get('Sound').error);
    for(const name of ['Unsound','Depends','Smuggled','Freed'])assert(hs.rules.get(name).error,name);
    assert(!hs.rules.has('Extra'));
    assert.match(hs.rules.get('Unsound').error.cmds,/hyp A/);
    assert.equal(layer.checkRuleGate(modern('⊢A','rule')),false);
}
{
    const {gui,fs,hs,layer}=fixture(true);
    const symbol={type:'replvar',name:'offdiag'},x=old('x'),y=old('y');
    const id=fs.metaNewVerb([symbol,old('~x=y'),[x,y]],'元规则生成*');
    gui.deductions.push(id);
    const defs=prepareDefinitions(gui).rules;
    assert(defs.includes(id+':ax:'));
    const earned='a7:ax:⊢$A=$A;',lab='asepx:ax:⊢∀x:∃y:∀z:(z∈y↔(z∈x∧$0));';
    layer.trustNotebookAxioms(initialSurvivalRules+'\n'+earned+'\n'+defs,new SurvivalAccess(new Set(['a7'])));
    layer.addRules(['a7:ax:.',id+':ax:.','Extra:ax:⊢$0','a3:ax:.','asepx:ax:.','apn5x:ax:.',
        'Depends:⊢A;d Extra A'].join('\n'),{keepRules:new Set(hs.rules.keys()),refresh:false});
    assert.equal(hs.rules.get('a7').toString(),'⊢$A=$A');
    assert.match(hs.rules.get(id).toString(),/offdiag/);
    for(const n of ['Extra','a3','asepx','apn5x','Depends'])assert(hs.rules.get(n).error,n);
    assert(!layer.checkRuleGate(modern('⊢$0','rule')));
    layer.trustNotebookAxioms(lab,null);
    layer.addRules('asepx:ax:.\nStillInvalid:ax:⊢$0',{keepRules:new Set(),refresh:false});
    assert(!hs.rules.get('asepx').error);
    assert(hs.rules.get('StillInvalid').error);
}
console.log('独立样例通过。保留 #nf、有条件宏和两种唯一存在定义，拒绝丢失的前提、捕获、伪造旧宏及传递依赖。');
