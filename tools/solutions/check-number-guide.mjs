// Cross-reference and boundary checks, independent of the end-to-end replay.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {assembleSolutions,typeSolutionFiles} from '../../guided/solutions/catalog.mjs';
import {buildContinuousGuide} from '../../guided/solutions/continuous-guide.mjs';
import {sections as fs,lessonFor as fsLesson} from '../../guided/content/logic/fs.mjs';
import {sections as tt,lessonFor as ttLesson} from '../../guided/content/types/tt.mjs';
import {buildLibrary} from '../../guided/course/library.mjs';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {ClassicSheets} from '../../guided/engine/classic-sheets.js';
import {context} from '../fixtures/fs-fixtures.mjs';
import {numberCorrections} from '../build/number-corrections.mjs';
import {numberMacros} from '../../guided/engine/number-macros.js';
import {numberPassages,numberStages} from '../../guided/solutions/number-reading.mjs';
import {numberLabels} from '../../guided/solutions/number-labels.mjs';
import {RuleParser} from '../../guided/engine/fs/metarule.js';

const read=async name=>JSON.parse(await readFile(new URL('../../guided/'+name+'.json',import.meta.url),'utf8'));
const [catalog,rewards,book,partials,...types]=await Promise.all([
    'data/catalog','data/rewards','content/classic-walkthroughs',
    'solutions/types/type-partials',...typeSolutionFiles.map(id=>'solutions/types/'+id)
].map(read));
const byLine=new Map(catalog.map(q=>[q.sourceLine,q]));
const lib=buildLibrary(catalog,[...fs,...tt],fsLesson,ttLesson);
const solutions=assembleSolutions(types,partials,book);
const guide=buildContinuousGuide(lib,rewards,solutions);
const parser=new ASTParser(),ruleParser=new RuleParser();
const tight=s=>parser.stringifyTight(parser.parse(s));
const used=new Map(),numbers=[];
for(const line of guide.order){
    if(line<2785)continue;
    const q=byLine.get(line),plan=guide.records[line],sections=book[line];
    if(!sections)continue;
    assert(plan.complete&&guide.stepByLine.has(line));
    const stages=numberStages(plan.sections);
    assert.equal(stages[0].index,0);
    assert(stages.every((s,i)=>s.title&&s.why&&s.index<plan.sections.length&&(!i||s.index>stages[i-1].index)));
    const end=sections.at(-1).results.at(-1).replace(/^录得 /,'');
    assert.equal(tight(end),tight(q.target),'最后一表的目标不符 '+line);
    const inspect=([name,...children])=>{
        if(children.length)return children.forEach(inspect);
        if(!/^b[A-Z]|^book/.test(name))return;
        assert(used.has(name),'缺少引理 '+name+' @ '+line);
        if(used.get(name)!==line)assert(plan.imports.some(ref=>ref.name===name&&ref.line===used.get(name)));
    };
    for(const table of plan.sections){
        assert.equal(table.results.length,table.commands.length);
        const groups=numberPassages(table)||[];
        assert(groups.every((g,i)=>g.start<table.commands.length-1&&(!i||g.start>groups[i-1].start)),table.title);
        for(const command of table.commands){
            const [cmd,name]=command.split(' ');
            assert(!command.includes('draft'),'不得引用测试占位符');
            if(cmd==='d')inspect(ruleParser.parse(name));
            if(cmd==='m'){
                assert(!used.has(name),'重复录制 '+name);
                assert(numberLabels[name],'缺少引理说明 '+name);
                used.set(name,line);
            }
        }
    }
    numbers.push({题号:line,单独表数:sections.length,单独命令:sections.flatMap(s=>s.commands).length,
        连续表数:plan.sections.length,连续命令:plan.sections.flatMap(s=>s.commands).length});
}
for(const [line,[before,after]] of numberCorrections){
    const q=byLine.get(line);
    assert.equal(q.target,after);
    assert.notEqual(tight(before),tight(after));
    assert(guide.records[line].complete&&guide.stepByLine.has(line));
    assert(guide.records[line].sections.length);
    assert(!lib.byId.get(q.id).challenge);
}
const q=byLine.get(2855);
const gui=context(q,[],undefined,true);
for(const id of ['dZ-','dQ0','dR3','dR*1','dR/1','dCauchy2R','dRising'])assert(!gui.getDeduction(id),id);
const grant=(...ids)=>context(q,ids,undefined,true);
const early=grant('dZ+','dZop','dR','dCauchy');
assert(early.getDeduction('dZ-')&&early.getDeduction('dR<='));
for(const name of numberMacros)assert(early.getDeduction(name).steps.length,name);
for(const name of ['dR*1','dR/1','dCauchy2R','dRising'])assert(!early.getDeduction(name),name);
const late=grant('dQn','dRn','dR*','dR/','dCauchy2R');
const definition=id=>parser.stringifyTight(late.getDeduction(id).conclusion);
assert.equal(definition('dR0'),tight('0r={x@Q|x<=0q&~x=0q}'));
assert.equal(definition('dR-3'),tight('-3r={x@Q|x<=-3q&~x=-3q}'));
assert.equal(definition('dR0.25'),tight('0.25r={x@Q|x<=0.25&~x=0.25}'));
assert.equal(definition('dQ0.00'),tight('0.00=Q((+0,+100))'));
assert(definition('dR*1').includes(tight(byLine.get(2836).target.split('⊢')[1].slice(0,-2))));
assert.equal(definition('dR/1'),tight('Vx:Vy:(x@R>y@R>0q@x>y/x=y*{z@Q|(z<=0q|Em:(m@Q\\x&~m<=0q&~z*m>=1q))})'));
assert(definition('dR/2').includes('~(y=0r)'));
assert.equal(definition('dRising'),tight('Vl:(Rising(l)<>(l<NXQ&Vu:Vv:Va:Vb:(((u,a)@l&(v,b)@l&u<=v)>a<=b)))'));
assert.equal(definition('dCauchy2R'),tight('Vl:((Cauchy(l)&Rising(l))>Cauchy2R(l)={q@Q|En:(n@N&Ey:(y@Q&(n,y)@l&~q>=y))})'));
// The endpoint belongs to the outer quantifier, not the comprehension.
const embed=grant(...book[2832][0].tools.flat());
const system=embed.formalSystem;
function applyRule(name,indices,...terms){
    assert(embed.getDeduction(name),name);
    return system.deduct({deductionIdx:name,conditionIdxs:indices,replaceValues:terms.map(t=>parser.parse(t))});
}
const schema=applyRule('dQ2R',[]);
const atTwo=applyRule('<a4',[schema],'2q');
assert.equal(parser.stringifyTight(system.propositions[atTwo].value),tight('2q@Q>Q2R(2q)={a@Q|a<=2q&~a=2q}'));
assert.throws(()=>applyRule('<a4',[schema],'a'),/约束/);
assert.equal(system.propositions.length,2);
const test=byLine.get(2849);
const workspace=context(test,book[2849][0].tools.flat(),undefined,true);
for(const cmd of book[2849][0].commands){
    const [,name,...args]=cmd.split(' '),r=workspace.getDeduction(name);
    workspace.formalSystem.deduct({deductionIdx:name,conditionIdxs:args.splice(0,r.conditions.length).map(Number),
        replaceValues:args.map(t=>parser.parse(t))});
}
workspace.cmd.astparser=parser;workspace.cmd.cmdBuffer=[];
const check=target=>ClassicSheets.prototype.check.call({gui:workspace,targets:new Map()},{...test,target});
assert(check(test.target));assert(!check(numberCorrections.get(2849)[0]));
console.table(numbers);
const sum=key=>numbers.reduce((total,entry)=>total+entry[key],0);
console.log(numbers.length+' 道数系题，单独输入 '+sum('单独命令')+' 条，保留前题笔记后共 '+sum('连续命令')+' 条、'+sum('连续表数')+' 张表。');
