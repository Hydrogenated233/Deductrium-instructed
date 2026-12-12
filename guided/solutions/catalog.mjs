import {sections as formal,lessonFor as formalLesson} from '../content/logic/fs.mjs';
import {sections as types,lessonFor as typeLesson} from '../content/types/tt.mjs';
import {buildLibrary} from '../course/library.mjs';
import {numberSketches} from './number-sketches.mjs';

async function json(path){
    const response=await fetch(new URL(path,import.meta.url));
    if(!response.ok)throw Error('无法读取攻略文件 '+path);
    return response.json();
}
export async function loadSolutions(){
    const files=typeSolutionFiles;
    const [full,partials,classic]=await Promise.all([
        Promise.all(files.map(id=>json('./types/'+id+'.json'))),
        json('./types/type-partials.json'),
        json('../content/classic-walkthroughs.json')
    ]);
    return assembleSolutions(full,partials,classic);
}
export function assembleSolutions(full,partials,classic){
    const records=Object.assign({},numberSketches,...full);
    for(const [line,sections] of Object.entries(classic)){
        records[line]={sections,requires:sections.flatMap(part=>part.requires||[]),tools:sections.flatMap(part=>part.tools||[])};
    }
    for(const [line,part] of Object.entries(partials)){
        if(records[line]?.sections?.length)continue;
        const lemmas=[part,...part.alsoProved||[]];
        records[line]={...part,tools:[...new Set(lemmas.flatMap(p=>p.tools||[]))],
            requires:[...new Set(lemmas.flatMap(p=>p.requires||[]))]};
    }
    return records;
}
export const typeSolutionFiles=['type-early','type-late','type-counting','type-refutations','type-permutations','type-spheres'];
export async function loadGuide(){
    const [questions,rewards,records,{buildContinuousGuide}]=await Promise.all([
        json('../data/catalog.json'),json('../data/rewards.json'),loadSolutions(),import('./continuous-guide.mjs')
    ]);
    const library=buildLibrary(questions,[...formal,...types],formalLesson,typeLesson);
    return buildContinuousGuide(library,rewards,records);
}
