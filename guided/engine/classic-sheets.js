import {ASTMgr} from './fs/astmgr.js';
import {SavesParser} from './fs/savesparser.js';

const codec=new SavesParser(),ast=new ASTMgr();
const newId=()=>Array.from(crypto.getRandomValues(new Uint32Array(4)),v=>v.toString(16).padStart(8,'0')).join('');
const button=(label,click)=>{const b=document.createElement('button');b.type='button';b.textContent=label;b.onclick=click;return b;};

// The active sheet lives in FormalSystem.propositions. All other sheets are
// ordinary save records. Switching sheets does not replay a macro or add a rule.
export class ClassicSheets {
    constructor(gui,saved,changed){
        this.gui=gui;this.changed=changed;this.prior=saved;
        this.nav=document.getElementById('classic-sheets');
        const book=saved?.classic;
        this.sheets=book?structuredClone(book.sheets):[{id:newId(),name:'推理表 1',rows:[],input:''}];
        this.current=book?.index??0;
        const rows=this.rows();
        if(book&&JSON.stringify(rows)!==JSON.stringify(this.sheets[this.current].rows)){
            this.current=this.sheets.push({id:newId(),name:'导入的推理表',rows,input:''})-1;
        }
        this.gui.actionInput.value=this.sheets[this.current].input||'';
        this.sheets[this.current].rows=rows;
        this.targets=new Map();
        this.installBatchInput();
        this.render();
    }
    rows(){return this.gui.getProps().map(p=>codec.serializeProposition(p));}
    capture(){
        const sheet=this.sheets[this.current],cmd=this.gui.cmd;
        sheet.rows=this.rows();
        sheet.input=[...(cmd.cmdBuffer[0]==='entr'?[]:cmd.cmdBuffer.filter(v=>typeof v==='string'&&v!=='## error')),this.gui.actionInput.value].filter(Boolean).join(' ');
        return sheet;
    }
    save(){
        this.capture();
        return {...(this.prior?.notebook?{notebook:this.prior.notebook}:{}),active:true,
            classic:{index:this.current,sheets:structuredClone(this.sheets)}};
    }
    captureDraft(){return {classic:true,...structuredClone(this.capture())};}
    resumeDraft(draft){
        if(!Array.isArray(draft.rows))throw Error('这份草稿使用了另一种命令格式，请从存档中的历史推理表查看原文。');
        const props=draft.rows.map(r=>codec.deserializeProposition(r));
        this.capture();
        let i=this.sheets.findIndex(s=>s.id===draft.id);
        if(i<0){i=this.sheets.length;this.sheets.push({id:newId(),name:draft.name||'恢复的草稿'});}
        Object.assign(this.sheets[i],{rows:structuredClone(draft.rows),input:draft.input||''});
        this.activate(i,props);this.changed();
    }
    activate(i,props){
        const cmd=this.gui.cmd;
        cmd.escClear=true;cmd.clearCmdBuffer();cmd.lastDeduction=null;cmd.showhints([]);
        this.current=i;this.gui.formalSystem.propositions=props??this.sheets[i].rows.map(r=>codec.deserializeProposition(r));
        this.gui.updatePropositionList(true);
        this.gui.actionInput.value=this.sheets[i].input||'';
        this.render();
    }
    switchTo(i){
        if(this.current===i)return;
        this.capture();this.activate(i);this.changed();
    }
    add(copy=false,index=this.current){
        this.capture();
        const src=this.sheets[index],item=copy?{...structuredClone(src),id:newId(),name:src.name+' 副本'}:
            {id:newId(),name:'推理表 '+(this.sheets.length+1),rows:[],input:''};
        this.sheets.push(item);this.activate(this.sheets.length-1);this.changed();
    }
    render(){
        const nav=this.nav,active=this.sheets[this.current];
        nav.replaceChildren();
        const tabs=document.createElement('div');tabs.className='classic-tabs';tabs.setAttribute('role','tablist');
        const drop=(target,run)=>{
            target.ondragover=e=>{if(e.dataTransfer.types.includes('application/x-deductrium-sheet'))e.preventDefault();};
            target.ondrop=e=>{const id=e.dataTransfer.getData('application/x-deductrium-sheet'),i=this.sheets.findIndex(s=>s.id===id);if(i<0)return;e.preventDefault();run(i);};
        };
        for(const [i,sheet] of this.sheets.entries()){
            const b=button(sheet.name,()=>this.switchTo(i));b.setAttribute('role','tab');b.setAttribute('aria-selected',String(active===sheet));
            b.draggable=true;b.ondragstart=e=>e.dataTransfer.setData('application/x-deductrium-sheet',sheet.id);
            b.ondblclick=()=>rename();
            drop(b,idx=>{if(idx===i)return;this.capture();const [moved]=this.sheets.splice(idx,1);this.sheets.splice(i,0,moved);
                this.current=this.sheets.indexOf(active);this.render();this.changed();});
            tabs.append(b);
        }
        const rename=()=>{
            const input=document.createElement('input');input.setAttribute('aria-label','推理表名称');input.value=active.name;
            const target=tabs.querySelector('[aria-selected=true]');target.replaceWith(input);input.focus();input.select();
            let done=false;const finish=commit=>{if(done)return;done=true;if(commit&&input.value.trim()){active.name=input.value.trim();this.changed();}this.render();};
            input.onkeydown=e=>{if(['Enter','Escape'].includes(e.key)){e.preventDefault();e.stopPropagation();finish(e.key==='Enter');}};
            input.onblur=()=>finish(true);
        };
        const add=button('＋',()=>this.add());add.setAttribute('aria-label','新建推理表');add.title='新建推理表；把表签拖到这里可复制';
        drop(add,i=>this.add(true,i));
        nav.append(tabs,add,button('复制表',()=>this.add(true)),button('改名',rename));
        if(this.sheets.length>1)nav.append(button('关闭表',()=>{
            if(this.capture().rows.length&&!confirm('关闭「'+active.name+'」并移除其中的证明行？'))return;
            this.sheets.splice(this.current,1);this.activate(Math.min(this.current,this.sheets.length-1));this.changed();}));
        const old=this.prior?.notebook?.s?.sheets;
        if(old?.length){
            const box=document.createElement('details'),label=document.createElement('summary');
            label.textContent='历史推理表原文';box.append(label);
            for(const sheet of old){const heading=document.createElement('strong'),pre=document.createElement('pre');heading.textContent=sheet.name;pre.textContent=sheet.cmds;box.append(heading,pre);}
            nav.append(box);
        }
    }
    fillLine(text){
        const cmd=this.gui.cmd;
        if(cmd.cmdBuffer.length===1&&cmd.cmdBuffer[0]==='hyp'&&!this.gui.actionInput.value.trim()){
            cmd.escClear=true;cmd.clearCmdBuffer();
        }
        if(this.gui.cmd.cmdBuffer.length||(this.gui.actionInput.value.trim()&&this.gui.actionInput.value!==text))
            throw Error('输入栏里还有一条命令。先执行它或按 Esc 清空，再填入这一步。');
        this.gui.cmd.escClear=true;this.gui.cmd.clearCmdBuffer();this.gui.actionInput.value=text;
        this.gui.actionInput.focus();this.gui.actionInput.dispatchEvent(new Event('input',{bubbles:true}));
    }
    installBatchInput(){
        const gui=this.gui,cmd=gui.cmd,input=gui.actionInput;
        const original=cmd.actionInputKeydown.bind(cmd);
        cmd.actionInputKeydown=e=>{
            if(e.key!=='Enter')return original(e);
            if(e.shiftKey||e.isComposing)return;
            e.preventDefault?.();
            // A full command after a hypothesis starts a new action. A bare
            // formula still uses the original repeated hypothesis entry.
            const entered=input.value;
            if(cmd.cmdBuffer.length===1&&cmd.cmdBuffer[0]==='hyp'&&/^(?:hyp|d|m)\s+\S/.test(entered.trim())){
                cmd.escClear=true;cmd.clearCmdBuffer();input.value=entered;
            }
            if(!input.value.trim().includes('\n'))return original(e);
            if(cmd.cmdBuffer.length){gui.hintText.textContent='先按 Esc 结束当前命令，再粘贴多行证明。';return;}
            const lines=input.value.split(/\r?\n/).map(x=>x.trim()).filter(Boolean);
            const priorMode=gui.skipRendering;
            const initialRuleCount=gui.deductions.length;
            gui.skipRendering=true;
            try{
                for(const [i,line] of lines.entries()){
                    const before=gui.getProps().length,match=line.match(/^m(?:acro)?\s+(\S+)$/);
                    const newRule=match&&!gui.formalSystem.deductions[match[1]];
                    input.value=line;original({key:'Enter'});
                    const doneMacro=match&&newRule&&gui.formalSystem.deductions[match[1]];
                    const doneRow=gui.getProps().length>before&&!cmd.cmdBuffer.includes('## error');
                    if(!doneMacro&&!doneRow&&line!=='clear'){
                        const why=gui.hintText.textContent;cmd.escClear=true;cmd.clearCmdBuffer();
                        input.value=lines.slice(i).join('\n');gui.hintText.textContent='停在第 '+(i+1)+' 条。'+why;break;
                    }
                    // Old hyp stays in hypothesis-entry mode for the next entry.
                    if(cmd.cmdBuffer[0]==='hyp'){cmd.escClear=true;cmd.clearCmdBuffer();}
                }
            }finally{
                gui.skipRendering=priorMode;
                if(!priorMode){
                    if(initialRuleCount!==gui.deductions.length)gui.updateDeductionList();
                    gui.updatePropositionList(true);
                }
                this.changed();
            }
        };
    }
    check(q){
        if(!this.targets.has(q.id))this.targets.set(q.id,this.gui.cmd.astparser.parse(q.target));
        const target=this.targets.get(q.id),fs=this.gui.formalSystem;
        if(q.kind==='d')return Object.values(fs.deductions).some(d=>d.from.endsWith('*')&&ast.equal(d.value,target));
        const rows=this.gui.getProps();
        return !!rows[0]?.from&&rows.some(row=>ast.equal(row.value,target));
    }
}
