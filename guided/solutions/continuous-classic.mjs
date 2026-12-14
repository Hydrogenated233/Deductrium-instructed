import {RuleParser} from '../engine/fs/metarule.js';
import {experiment} from '../engine/tools-for.mjs';

const parser=new RuleParser();
const recordedName=sheet=>sheet.commands.at(-1)?.match(/^m (\S+)$/)?.[1];
const fingerprint=sheet=>JSON.stringify([sheet.commands,sheet.results]);
const recordingBody=(sheet,hoisted=false)=>JSON.stringify([
    sheet.commands.slice(0,hoisted?-2:-1),
    hoisted?sheet.results.slice(0,-1):sheet.results,
]);
const reusableRows=12, maxOrigins=3;

function ordinaryProof({q,recipe}){
    return (q.kind==='p'||q.kind==='d')&&!experiment(q)&&recipe?.sections?.length;
}

function deductionTree(command){
    const name=command.match(/^d (\S+)/)?.[1];
    return name?parser.parse(name):null;
}

function normalize(sheet,aliases){
    const names=new Set();
    let changed=false;
    const commands=sheet.commands.map(command=>{
        const tokens=deductionTree(command);
        if(!tokens)return command;
        let replaced=false;
        function visit([name,...children]){
            if(children.length)return [name,...children.map(visit)];
            const alias=aliases.get(name)?.name??name;
            names.add(alias);
            replaced||=name!==alias;
            return [alias];
        }
        const normalized=visit(tokens);
        if(!replaced)return command;
        changed=true;
        return command.replace(/^d \S+/,'d '+parser.stringify(normalized));
    });
    return {sheet:changed?{...sheet,commands}:sheet,names};
}

function recordingsToHoist(ordered){
    const earlier=new Map(),hoisted=new Map();
    for(const entry of ordered){
        if(!ordinaryProof(entry))continue;
        for(const sheet of entry.recipe.sections){
            const name=recordedName(sheet);
            const line=Number(name?.match(/^bookInput(\d+)$/)?.[1]);
            const previous=earlier.get(line);
            if(!previous||hoisted.has(line))continue;
            const proof={commands:sheet.commands.slice(0,-1),results:sheet.results.slice(0,-1)};
            if(fingerprint(previous)!==fingerprint(proof))continue;
            // Recording clears the original workbench's propositions. Apply
            // the newly recorded theorem so the gate can still be submitted.
            hoisted.set(line,{name,sheet:{
                ...previous,
                commands:[...previous.commands,sheet.commands.at(-1),'d '+name],
                results:[...previous.results,sheet.results.at(-1),previous.results.at(-1)],
            }});
        }
        const final=entry.recipe.sections.at(-1);
        const canRecord=entry.recipe.sections.some(sheet=>sheet.tools?.flat().includes('macro'));
        // A closed conclusion can be reapplied without asking students for
        // replacement arguments that the standalone proof never listed.
        if(entry.q.kind==='p'&&canRecord&&final.commands.length&&
            !final.results.at(-1).includes('$')&&final.commands.every(command=>command.startsWith('d '))){
            earlier.set(entry.line,final);
        }
    }
    return hoisted;
}

function carryRequirements(sections,dropped){
    if(!dropped.length)return;
    const first={...sections[0]};
    for(const key of ['tools','requires']){
        const values=new Map();
        for(const value of [...dropped.flatMap(sheet=>sheet[key]||[]),...(first[key]||[])]){
            values.set(JSON.stringify(value),value);
        }
        if(values.size)first[key]=[...values.values()];
    }
    sections[0]=first;
}

function collect(ordered,hoisted,baseline,onSheet){
    const result=new Map(),available=new Map(),aliases=new Map(),bodies=new Map();
    for(const entry of ordered){
        const {line,q,recipe}=entry;
        if((q.kind!=='p'&&q.kind!=='d')||!recipe?.sections?.length)continue;
        const sections=[],imports=[],exports=[];
        result.set(line,{sections,imports,exports});
        if(experiment(q)){
            sections.push(...recipe.sections);
            if(onSheet)sections.forEach((sheet,i)=>onSheet(sheet,line,i));
            continue;
        }
        const imported=new Set(),dropped=[];
        const sources=new Set(baseline?.get(line)?.imports.map(rule=>rule.line));
        for(const [index,original] of recipe.sections.entries()){
            const final=index===recipe.sections.length-1;
            const added=final?hoisted.get(line):null;
            const {sheet,names}=normalize(added?.sheet??original,aliases);
            const name=added?.name??recordedName(sheet);
            const signature=name?recordingBody(sheet,!!added):null;
            if(!final&&name){
                const same=available.get(name)??aliases.get(name);
                const alternatives=baseline?(bodies.get(signature)||[]):[];
                const existing=alternatives.find(rule=>rule.line!==line&&sources.has(rule.line));
                const additional=sheet.commands.length>=reusableRows&&sources.size<maxOrigins
                    ?alternatives.find(rule=>rule.line!==line):null;
                const prior=same?.line!==line&&same?.signature===signature?same:existing??additional;
                if(prior){
                    onSheet?.(original,prior.line,prior.index);
                    if(name!==prior.name)aliases.set(name,prior);
                    sources.add(prior.line);
                    dropped.push(sheet);
                    continue;
                }
            }
            for(const used of names){
                const origin=available.get(used);
                if(!origin||origin.line===line||used===added?.name||imported.has(used))continue;
                imported.add(used);
                sources.add(origin.line);
                const ref={name:used,line:origin.line};
                imports.push(ref);
                const shared=result.get(origin.line).exports;
                if(!shared.some(rule=>rule.name===used))shared.push(ref);
            }
            onSheet?.(original,line,sections.length);
            sections.push(sheet);
            if(name){
                const rule={name,line,signature,index:sections.length-1};
                available.set(name,rule);
                if(!bodies.has(signature))bodies.set(signature,[]);
                bodies.get(signature).push(rule);
            }
        }
        carryRequirements(sections,dropped);
    }
    return result;
}

// Keep standalone recipes intact. Exact-name copies establish the necessary
// sources first. Identical bodies can reuse those sources. Only substantial
// proofs justify asking the learner for an additional source.
// The textbook keeps duplicate sheets and original rule names. Let the index
// builder follow the exact reuse decision, including a recording moved earlier.
export function continuousClassic(ordered,onSheet){
    const hoisted=recordingsToHoist(ordered);
    return collect(ordered,hoisted,collect(ordered,hoisted,null),onSheet);
}
