import {theoremPacks as definitions} from '../content/logic/theorem-packs.mjs';
import {proofUnlocks} from './proof-unlocks.mjs';
import {tolls} from './economy.mjs';

// Use the prerequisite checked at purchase time, never the nearby examples or
// the later question where a continuous proof chooses to spend the money.
export const theoremPacks=definitions.map(pack=>{
    const fee=tolls.find(gate=>gate.grants.includes(pack.id));
    const lines=fee?.after??proofUnlocks.find(route=>route.tools.includes(pack.id))?.lines;
    if(lines?.length!==1)throw Error('定理包需要一项明确的前置练习 '+pack.id);
    return {...pack,fee,line:lines[0]};
});
export const packById=new Map(theoremPacks.map(pack=>[pack.id,pack]));
export const packsFor=q=>theoremPacks.filter(pack=>pack.line===q.sourceLine);
export const packTerms=pack=>[pack.title,pack.id,pack.questionAlias,...pack.rules];
