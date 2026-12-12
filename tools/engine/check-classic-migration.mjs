import assert from 'node:assert/strict';
import {readFile,readdir} from 'node:fs/promises';
import {LegacyCodec} from '../../guided/engine/legacy-codec.js';
import {FSGui} from '../../guided/engine/fs/gui.js';
import {initFormalSystem} from '../../guided/engine/fs/initial.js';
import {SavesParser} from '../../guided/engine/fs/savesparser.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {HSLayer} from '../../guided/engine/v2/hs/main.js';
import {HilbertSystem} from '../../guided/engine/v2/hs/core/core.js';
import {SurvivalAccess} from '../../guided/engine/v2/hs/access.js';
import {getSurvivalRules} from '../../guided/engine/v2/hs/rewards.js';
import {initialSurvivalRules} from '../../guided/engine/v2/hs/core/initial.js';
import {createClassicMigration} from '../../guided/engine/hs/hs-import-classic.js';
import {readSavedRule,savedRuleSnapshot} from '../../guided/engine/hs/hs-saved-steps.js';
import {savedStepFormulae} from '../../guided/engine/hs/hs-saved-steps-worker.js';

const dir=new URL('../../saves/',import.meta.url);
const filename=(await readdir(dir)).find(name=>name.endsWith('.txt'));
const parts=new LegacyCodec('survival').deserializeStr((await readFile(new URL(filename,dir),'utf8')).trim()).split('-(=)-');
const rewardCatalog=JSON.parse(await readFile(new URL('../../guided/data/rewards.json',import.meta.url),'utf8'));
const rewardIds=new Set(JSON.parse(parts[0])[0]);
for(const r of rewardCatalog)if(rewardIds.has(r.hash)||rewardIds.has(r.id))rewardIds.add(r.name);
const {fs}=initFormalSystem(false),input=JSON.parse(parts[2]);
const {arrD}=new SavesParser().deserializeArr(fs,input);
fs.fastmetarules='cvuqe><:#zZQRR';
const gui=Object.assign(Object.create(FSGui.prototype),{formalSystem:fs,deductions:arrD,metarules:[],cmd:{cmdBuffer:[]}});
const hs=new HilbertSystem(), sheets={sheets:[{}],activeIndex:0,saveCurrentSheet(){},render(){}};
const layer=Object.assign(Object.create(HSLayer.prototype),{
    hilbertSystem:hs,ruleList:[],ruleListView:{refresh(){}},propListView:{setData(){}},
    getSheetGui:()=>sheets,survivalAccess:new SurvivalAccess(rewardIds)
});
layer.addRules(initialSurvivalRules,{refresh:false});
layer.addRules(getSurvivalRules(rewardIds,hs.rules,hs.renamedSysRule),{refresh:false});
const migration=createClassicMigration(gui,layer);
assert.deepEqual(migration.migrateCurrent('我的证明'),{status:'empty',rows:0});
const errors={},success=[];
const scan=process.argv.includes('--scan');
const selected=scan?Object.keys(input[4]).filter(name=>input[4][name][2]?.length):
    process.argv.length>2?process.argv.slice(2):['s1','s2','s3','s4','n0','n1','n2','b1.1','s12','s22','s36','s45','s50'];
for(const name of selected){
    const before=layer.ruleList.length;
    try{
        const alias=migration.useRule(name);
        assert(alias,'requires active rule');
        assert(hs.rules.get(alias)?.step?.length,'must carry proof');
        const count=layer.ruleList.length;
        assert.equal(migration.useRule(name),alias);
        assert.equal(layer.ruleList.length,count,'duplicate import');
        success.push(name);
    }catch(e){assert.equal(layer.ruleList.length,before,'partially imported failed proof');errors[name]=String(e)}
}
if(scan){
    const reasons={};
    for(const message of Object.values(errors)){
        let reason=message.replace(/^.+：/,'').replace(/^AssertionError.*$/,'未开放的规则或内部名称');
        if(message.includes('16000'))reason='大型宏展开超过一次回放预算';
        reasons[reason]=(reasons[reason]??0)+1;
    }
    console.log({count:selected.length,passed:success.length,reasons});
    if(process.env.MIGRATION_DETAILS)for(const [name,message] of Object.entries(errors))if(!message.includes('16000'))console.log(name,message);
}else console.log({success,errors});
assert(success.includes('s1'));
if(process.argv.length===2)assert.deepEqual(errors,{});
assert.equal(migration.useRule('aExt'),'aext');
const oldUnique=migration.useRule('dE!');
assert(hs.rules.get(oldUnique).step?.length);
assert.match(hs.rules.get(oldUnique).toString(),/∃!\$0:\$1↔∃\$0:\$1∧∀\$0:∀\$2:/);
assert(migration.useRule('s35'));
assert(hs.rules.get('s36')?.assertions.length||!selected.includes('s36'));
const archived=readSavedRule(gui,'s35');
assert.equal(archived.length,1);
assert.equal(archived.step(0).call,'dE!');
assert.deepEqual(savedStepFormulae(savedRuleSnapshot(gui,'s35')),[archived.conclusion]);
const identity=readSavedRule(gui,'s1');
assert.deepEqual(identity.step(4),{number:5,call:'mp',arguments:[],premises:[3,4]});
assert.equal(savedStepFormulae(savedRuleSnapshot(gui,'s1')).at(-1),identity.conclusion);
const parser=new ASTParser();
fs.deduct({deductionIdx:'s1',conditionIdxs:[],replaceValues:[parser.parse('p')]});
const before=structuredClone(fs.propositions);
assert.equal(migration.migrateCurrent('我的证明').status,'restored');
assert.equal(hs.props.at(-1).ast.toString(),'P→P');
assert.deepEqual(fs.propositions,before);
const old=fs.propositions[0].from.deductionIdx;
fs.propositions[0].from.deductionIdx='missing-rule';
const archive=migration.migrateCurrent('这一页');
assert.equal(archive.status,'preserved');
assert.equal(archive.archive[0].formula,'p>p');
assert.equal(archive.archive[0].rule,'missing-rule');
assert.match(archive.reason,/第 1 行/);
assert.equal(hs.props.length,1);
fs.propositions[0].from.deductionIdx=old;
