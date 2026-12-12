import {uniqueBridge} from './hs-unique-bridge.js';
import {HSLayer} from '../v2/hs/main.js';
import {HilbertSystem} from '../v2/hs/core/core.js';
import {HSParser} from '../v2/hs/core/parser.js';
import {initialCreativeRules} from '../v2/hs/core/initial.js';

let expanded;
const someName=(node,test)=>node.nodes.length?node.nodes.some(n=>someName(n,test)):test(node.name);
export function uniqueCommands(system){
    const parser=new HSParser();
    const missing=uniqueBridge.commands.some(text=>{
        const cmd=parser.parse(text,'cmd');
        return cmd.name==='d'&&someName(cmd.nodes[0],n=>n.startsWith('.')&&!system.rules.get(system.getSysRuleName(n)));
    });
    if(!missing)return uniqueBridge.commands;
    if(expanded)return expanded;
    // A player may own the definition before buying the convenience theorem
    // packages. Inline their proofs in a scratch system without granting any
    // of those packages or copying their rules into the player's library.
    const scratch=new HilbertSystem();
    const layer=Object.assign(Object.create(HSLayer.prototype),{hilbertSystem:scratch,ruleList:[],ruleListView:{idCounter:1}});
    layer.addRules(initialCreativeRules,{refresh:false});
    const guards=parser.parse(uniqueBridge.signature,'rule').nodes.slice(0,-1).map(a=>'hyp '+a);
    scratch.fromCmd([...guards,...uniqueBridge.commands].map(c=>parser.parse(c,'cmd')));
    for(;;){
        const uses=[...new Set(scratch.flatProps.values())].filter(p=>p.from.type==='d'&&someName(p.from.data.deduction,n=>n.startsWith('.')));
        if(!uses.length)break;
        for(const p of uses)scratch.expand(p);
    }
    const rule=scratch.m('BookUnique');
    if(rule.toString()!==uniqueBridge.signature)throw Error('内联后的唯一存在规则改变了证明条件');
    return expanded=scratch.genCmd(rule.step).slice(guards.length);
}
