import {readFile} from 'node:fs/promises';
import {verifyTypeSolutions} from './verify-type-solutions.mjs';

const data=JSON.parse(await readFile(new URL('../../guided/solutions/types/type-partials.json',import.meta.url),'utf8'));
const selected=process.argv.slice(2).map(Number);
for(const [line,item] of Object.entries(data)){
    if(selected.length&&!selected.includes(+line))continue;
    for(const lemma of [item,...item.alsoProved||[]]){
        const entries={[line]:{tools:lemma.tools,sections:lemma.partialSections,budget:lemma.budget}};
        const errors=await verifyTypeSolutions(entries,{
            lemmaTargets:new Map([[+line,lemma.lemmaTarget]]),
            report:(id,error)=>console.log((error?'FAIL':'PASS')+' 引理 '+id+' '+(error||lemma.lemmaTarget))
        });
        if(Object.keys(errors).length)process.exitCode=1;
    }
}
