import {Core} from './core.js';
import {courseSyntax,reviveDefinitionType} from './notebook-judge.js';

// The notebook stays editable while its saved rows are checked in source order.
// Only this live run may publish a result into the current editor.
export class NotebookReplay {
    constructor(gui,status,retry,onDone){
        this.gui=gui;this.status=status;this.retry=retry;this.onDone=onDone;
        this.retries=new WeakSet();
        this.checkedCount=0;this.elapsed=0;
    }
    stop(){
        clearTimeout(this.timer);
        clearTimeout(this.progressTimer);
        this.recordTime();
        this.run?.worker.terminate();
        this.run=null;
    }
    recordTime(){
        if(this.runningSince!=null){
            this.elapsed+=performance.now()-this.runningSince;
            this.runningSince=null;
        }
    }
    schedule(){
        clearTimeout(this.timer);
        if(this.active)this.timer=setTimeout(()=>this.advance(),0);
    }
    setActive(active){
        this.active=active;
        if(active)this.schedule();
        else clearTimeout(this.timer);
    }
    invalidate(start){
        const gui=this.gui,rows=gui.getInhabitatArray(),run=this.run;
        const current=run?.queue[0];
        if(current && run.index<start && this.isCurrent(run,current,rows) &&
            rows.slice(0,run.index).every((row,index)=>row===run.rows[index])){
            run.rows=rows;
            if(run.queue.at(-1).index>=start)run.restartAt=Math.min(run.restartAt,start);
        }else{
            this.stop();
        }
        for(const input of rows.slice(start)){
            this.retries.delete(input);
            input.verifiedAst=null;input.courseCertificate=null;
            if(input.value.trim())this.gui.markRowPending(input);
        }
        gui.userDefinedConsts.length=Math.min(start,gui.userDefinedConsts.length);
        this.schedule();
    }
    retryErrors(){
        const rows=this.gui.getInhabitatArray();
        if(!rows.some(input=>input.parentElement.classList.contains('pending'))){
            const failed=rows.filter(input=>input.parentElement.classList.contains('error'));
            // The native kernel can mutate deferred constraints even when reading an earlier
            // definition. In that case retain all intervening checks, in their original order.
            if(failed.length && (Object.values(this.gui.core.state.defTypes).some(type=>type?.[1]?.defered.length) ||
                this.gui.userDefinedConsts.some(def=>def?.[2]?.type?.[1]?.defered.length))){
                this.invalidate(rows.indexOf(failed[0]));return;
            }
            for(const input of failed){
                this.retries.add(input);
                this.gui.markRowPending(input);
            }
        }
        this.schedule();
    }
    isCurrent(run,job,rows=run.rows){
        const input=job.input;
        return rows[job.index]===input && input.isConnected && input.value===job.original &&
            run.signature===this.gui.signatureGeneration && !input.matches(':focus') &&
            this.gui.editingRow!==input && input.parentElement.classList.contains('pending');
    }
    advance(){
        if(!this.active||this.run?.queue.length)return;
        const gui=this.gui;
        if(!this.run){
            const rows=gui.getInhabitatArray();
            const first=rows.findIndex(el=>el.parentElement.classList.contains('pending'));
            if(first<0){
                const errors=rows.filter(el=>el.parentElement.classList.contains('error')).length;
                if(this.checkedCount){
                    const timedOut=rows.filter(el=>el.parentElement.classList.contains('timed-out')).length;
                    const incomplete=rows.filter(el=>el.parentElement.classList.contains('infering')).length;
                    const details=[errors>timedOut && (errors-timedOut)+' 行有误',timedOut && timedOut+' 行超时',
                        incomplete && incomplete+' 行待补全'].filter(Boolean);
                    this.status.textContent='本轮复核 '+this.checkedCount+' 行，用时 '+(this.elapsed/1000).toFixed(1)+' 秒。'+
                        (details.length?'笔记中'+details.join('，')+'。':'全部通过。');
                    this.checkedCount=0;this.elapsed=0;
                }
                this.retry.hidden=!errors;this.onDone();return;
            }
            const prefix=[],bodies=new Map();
            for(let i=0;i<first;i++){
                const def=gui.userDefinedConsts[i];
                if(!def)continue;
                const [name,body,meta]=def;
                if(meta.signature!==gui.signatureGeneration){
                    this.invalidate(i);return;
                }
                if(!meta.available||meta.dependencies.some(([k,v])=>bodies.get(k)!==v))continue;
                bodies.set(name,body);
                prefix.push({name,body,type:meta.type,infering:rows[i].parentElement.classList.contains('infering')});
            }
            try{
                const worker=new Worker(new URL('./notebook-worker.js',import.meta.url),{type:'module'});
                const run=this.run={worker,rows,bodies,index:first,signature:gui.signatureGeneration,queue:[],restartAt:Infinity};
                worker.onmessage=({data})=>{if(this.run===run)this.accept(run,data);};
                worker.onerror=()=>{if(this.run===run)this.fail();};
                worker.onmessageerror=worker.onerror;
                worker.postMessage({signature:gui.notebookSignature(),prefix});
            }catch{this.fail();return;}
        }
        const run=this.run;
        if(!run.rows[run.index]?.parentElement?.classList.contains('pending')){
            // A selective retry can skip checked definitions. Rebuild its exact prefix at the next gap.
            this.stop();this.schedule();return;
        }
        // Queue a few adjacent rows on the same serial worker so it can continue while the UI paints.
        for(let index=run.index;index<Math.min(run.index+8,run.rows.length);index++){
            const input=run.rows[index];
            if(!input.parentElement?.classList.contains('pending')||input.matches(':focus')||gui.editingRow===input)break;
            const original=input.value,source=courseSyntax(original.replace(/[\r\n\t]+/g,' '));
            const specialBudget=gui.checkBudgetForRow?.(source)||0;
            const budget=Math.max(Core.timeout,specialBudget);
            run.queue.push({index,input,original,source,budget});
            run.worker.postMessage({source,budget,certify:specialBudget>0});
            if(this.retries.has(input))break;
        }
        if(run.queue.length){
            this.runningSince=performance.now();
            this.showProgress(run);
        }
        else this.timer=setTimeout(()=>this.advance(),120);
    }
    showProgress(run){
        clearTimeout(this.progressTimer);
        const name=run.queue[0].source.match(/^\s*([^\s:=()]+)\s*:=/)?.[1];
        const label='正在复核第 '+(run.index+1)+' / '+run.rows.length+' 行'+(name?' · '+name:'');
        this.status.textContent=label;
        const start=performance.now();
        const tick=()=>{
            this.status.textContent=label+' · 已用 '+Math.floor((performance.now()-start)/1000)+' 秒';
            this.progressTimer=setTimeout(tick,1000);
        };
        this.progressTimer=setTimeout(tick,1000);
    }
    accept(run,{result,definition,certificate}){
        const job=run.queue.shift(),gui=this.gui;
        if(!this.isCurrent(run,job)){
            this.stop();this.schedule();return;
        }
        const {input,source}=job;
        const definitionRetried=this.retries.delete(input) && (gui.userDefinedConsts[run.index]||definition);
        input.value=source;
        gui.userDefinedConsts[run.index]=null;
        if(definition){
            const {name,body,type,dependencies}=definition;
            reviveDefinitionType(gui.core,type);
            gui.userDefinedConsts[run.index]=[name,body,{type,source,available:true,
                signature:run.signature,dependencies:dependencies.map(k=>[k,run.bodies.get(k)])}];
            run.bodies.set(name,body);
        }
        gui.finishNotebookRow(input,result,certificate.map(k=>[k,run.bodies.get(k)]));
        run.index++;this.checkedCount++;
        if(definitionRetried){this.invalidate(run.index);return;}
        const next=run.queue[0];
        if(run.index>=run.restartAt || (next && (!this.active || !this.isCurrent(run,next) ||
            next.budget!==Math.max(Core.timeout,gui.checkBudgetForRow?.(next.source)||0)))){
            this.stop();this.schedule();return;
        }
        if(run.queue.length){this.showProgress(run);return;}
        this.recordTime();
        clearTimeout(this.progressTimer);
        if(!this.active){this.stop();return;}
        this.advance();
    }
    fail(){
        this.stop();
        this.status.textContent='后台验算中断，草稿已保留。可以重试。';
        this.retry.hidden=false;
    }
}
