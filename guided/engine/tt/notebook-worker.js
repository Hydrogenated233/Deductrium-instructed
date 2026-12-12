import {Core} from './core.js';
import {judgeNotebookRow,checkDefinitionPuzzle,reviveDefinitionType} from './notebook-judge.js';

const core=new Core(),incomplete=new Set();
// The original kernel reads two optional debug flags from window.
self.window=self;
let reserved,puzzles;
self.onmessage=({data})=>{
    if(data.signature){
        const {opaque,reserved:names,puzzles:tests,...state}=data.signature;
        reserved=names;puzzles=tests;core.opaque=opaque;
        Object.assign(core.state,state);
        for(const type of Object.values(core.state.defTypes))reviveDefinitionType(core,type);
        for(const {name,body,type,infering} of data.prefix){
            core.state.userDefs[name]=body;
            core.state.defTypes[name]=reviveDefinitionType(core,type);
            if(infering)incomplete.add(name);
        }
        return;
    }
    Core.timeout=data.budget;
    let definition;
    const result=judgeNotebookRow(core,data.source,{
        reserved,isIncomplete:name=>incomplete.has(name),
        register:def=>{
            core.state.userDefs[def.name]=def.body;
            if(puzzles.has(def.name)&&!checkDefinitionPuzzle(core,def.name)){
                delete core.state.userDefs[def.name];
                throw '这个定义没有通过同名练习的计算检查';
            }
            definition=def;
        }
    });
    if(definition&&result.status==='incomplete')incomplete.add(definition.name);
    const certificate=data.certify&&result.status==='ok'&&result.ast.type===':'
        ?[...Core.getFreeVars(result.ast)].filter(key=>Object.hasOwn(core.state.userDefs,key)):[];
    self.postMessage({result,definition,certificate});
};
