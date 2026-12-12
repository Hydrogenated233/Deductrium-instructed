import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,readdirSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import path from 'node:path';
import {ASTParser} from '../../guided/engine/tt/astparser.js';
import {normalTypeTerm,typeDefinitionName} from '../../guided/solutions/continuous-type.mjs';

const directory=new URL('../../guided/solutions/types/',import.meta.url);
const parser=new ASTParser();
const publicDefinitions=new Map([['Fin',1569],['lenList',1602],['joinList',1628]]);
const recipeFiles=readdirSync(directory).filter(name=>/^type-.*\.json$/.test(name)).sort();
const readRecipeFile=name=>JSON.parse(readFileSync(new URL(name,directory),'utf8'));
const parseCommand=source=>parser.parse(source);
const definitionName=typeDefinitionName;

function* recipes(files){
    for(const [file,data] of files)for(const [line,item] of Object.entries(data)){
        for(const [variant,recipe] of [item,...item.alsoProved||[]].entries()){
            const sections=recipe.sections??recipe.partialSections;
            if(sections)yield {file,line:Number(line),variant,recipe,sections};
        }
    }
}

function definitions(files){
    const entries=[];
    for(const record of recipes(files)){
        const local=new Map();
        for(const [section,part] of record.sections.entries()){
            for(const [index,command] of part.commands.entries()){
                const ast=parseCommand(command),name=definitionName(ast);
                if(name===null)continue;
                assert(!local.has(name),'Repeated definition in a recipe: '+record.line+' '+name);
                // Resolve a name to the exact definition this recipe has loaded.
                const resolve=key=>local.has(key)?['definition',key,local.get(key)]:key;
                const normal=JSON.stringify(normalTypeTerm(ast.nodes[1],resolve));
                const digest=createHash('sha256').update(normal).digest('hex');
                local.set(name,digest);
                entries.push({...record,section,index,command,name,digest});
            }
        }
    }
    return entries;
}

function checkTypes(files){
    const groups=new Map(),rows=definitions(files);
    for(const entry of rows){
        if(!groups.has(entry.name))groups.set(entry.name,new Map());
        const group=groups.get(entry.name);
        if(!group.has(entry.digest))group.set(entry.digest,[]);
        group.get(entry.digest).push(entry.line);
    }
    const conflicts=[...groups].filter(([,group])=>group.size>1).map(([name,group])=>
        name+': '+[...group.values()].map(lines=>lines.join(', ')).join(' / '));
    assert.equal(conflicts.length,0,'Incompatible notebook definitions\n'+conflicts.join('\n'));
    for(const [name,line] of publicDefinitions){
        const canonical=rows.find(row=>row.name===name&&row.line===line);
        assert(canonical,'Missing defining exercise '+line+' for '+name);
        for(const row of rows.filter(row=>row.name===name)){
            assert.equal(row.command,canonical.command,'Noncanonical '+name+' definition in '+row.line);
        }
    }
    for(const {line,sections} of recipes(files)){
        const loaded=new Set();
        for(const part of sections)for(const command of part.commands){
            const term=parseCommand(command),name=definitionName(term);
            normalTypeTerm(name===null?term:term.nodes[1],reference=>{
                assert(!groups.has(reference)||loaded.has(reference),
                    'Guide term uses '+reference+' before its definition in '+line);
                return reference;
            });
            if(name!==null)loaded.add(name);
        }
    }
    return {recipes:[...recipes(files)].length,definitions:rows.length,names:groups.size};
}

async function checkSharedNotebook(files){
    const {verifyTypeSolutions}=await import('./verify-type-solutions.mjs');
    const entries=Object.assign({},...files.values());
    const seen=new Set();
    const exercises=[1423,807].map(line=>entries[line]);
    const sections=exercises.flatMap(recipe=>recipe.sections.map(section=>({
        ...section,
        commands:section.commands.filter(command=>{
            const name=definitionName(parseCommand(command));
            if(name===null)return true;
            const present=seen.has(name);
            seen.add(name);
            // This is the guide's documented behavior for definitions that
            // are identical to ones already present in the notebook.
            return !present;
        })
    })));
    assert(seen.has('guideLeft')&&seen.has('guideLeftQ807'));
    const tools=[...new Set(exercises.flatMap(recipe=>recipe.tools))];
    const errors=await verifyTypeSolutions({807:{tools,sections,refutation:true}});
    assert.deepEqual(errors,{});
    console.log('Verified guides 1423 and 807 in one notebook');
}

if(process.argv[1]&&import.meta.url===pathToFileURL(path.resolve(process.argv[1])).href){
    const files=new Map(recipeFiles.map(filename=>[filename,readRecipeFile(filename)]));
    const counts=checkTypes(files);
    console.log('Verified '+counts.definitions+' definitions across '+counts.recipes+' recipes ('+counts.names+' names)');
    if(process.argv.includes('--notebook'))await checkSharedNotebook(files);
}
