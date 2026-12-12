// Expand dynamically generated rule names in a worker, away from keyboard input.
import {initFormalSystem} from '../fs/initial.js';
import {SavesParser} from '../fs/savesparser.js';
import {ASTParser} from '../fs/astparser.js';
const parser=new ASTParser();
self.onmessage=({data})=>{
    const fs=initFormalSystem(data.creative).fs;
    fs.fastmetarules=data.fast;
    new SavesParser(data.creative).deserializeArr(fs,JSON.parse(data.fs));
    const names=data.names;
    // Give the book immediate access to stored macros and axioms before expansion.
    names.sort((a,b)=>Number(!fs.deductions[a])-Number(!fs.deductions[b]));
    let results=[];
    for(const name of names){
        try{
            const rule=fs.deductions[name]||fs.generateDeduction(name);
            if(rule)results.push([name,parser.stringifyTight(rule.value),rule.from,Boolean(rule.steps?.length)]);
        }catch{}
        if(results.length===24){postMessage(results);results=[];}
    }
    postMessage(results);
};
