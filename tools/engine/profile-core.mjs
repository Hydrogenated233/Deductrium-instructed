import {readFile} from 'node:fs/promises';

const reference=new URL('../../original/deductrium-20261212/deductrium-main/js/',import.meta.url);
const modules=new Set(['fs/formalsystem.js','fs/astmgr.js','fs/assertion.js','tt/core.js']);

// The workbench, grants, definitions and input stream stay identical. Keep
// the two literal corrections even in the baseline so arithmetic agrees.
export async function referenceSource(file){
    const name=file.replace(/^engine\//,'');
    if(!modules.has(name))return;
    const source=await readFile(new URL(name,reference),'utf8');
    if(name!=='fs/formalsystem.js')return source;
    return source.replace('int.replace(/^0*/, "") ?? "0"','int.replace(/^0*/, "") || "0"')
        .replace('x<=${num}&~x=${num}', 'x<=${num}q&~x=${num}q');
}

// Injected by Playwright only when profiling. Measure synchronous outer calls
// on the actual instance. A macro can invoke deduct and generateDeduction
// recursively, so never bill the inner calls again.
export function installProfiler(){
    window.profileCore=(instance,methods)=>{
        let ms=0,calls=0,busy=false;
        for(const name of methods){
            const original=instance[name];
            if(typeof original!=='function')throw Error('Unknown entry point '+name);
            instance[name]=function(...args){
                if(busy)return original.apply(this,args);
                const start=performance.now();
                busy=true;
                try{return original.apply(this,args);}
                finally{ms+=performance.now()-start;calls++;busy=false;}
            };
        }
        return ()=>({kernelMs:ms,outerCalls:calls});
    };
}
