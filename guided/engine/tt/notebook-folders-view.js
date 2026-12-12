// The DOM order is the kernel's proof order. Folder membership and the user's
// filing order affect the visible rows only.
export class NotebookFoldersView {
    folder='';
    positions=new Map();
    constructor(gui){
        this.gui=gui;
        this.select=document.getElementById('type-folder-select');
        this.up=document.getElementById('type-folder-up');
        this.children=document.getElementById('type-child-folders');
        this.empty=document.getElementById('type-folder-empty');
        this.lane=gui.inhabitList.closest('.lane-scroll');
        this.select.onchange=()=>this.open(this.select.value==='all'?null:this.select.value.slice(2));
        this.up.onclick=()=>this.open(gui.folders.folders.get(this.folder)?.parent??'');
        this.observer=new MutationObserver(()=>this.refresh());
        this.observer.observe(gui.inhabitList,{childList:true});
    }
    open(id,{restore=false}={}){
        const next=id===null||this.gui.folders.folders.has(id)?id:'';
        const changed=next!==this.folder;
        if(changed&&!restore)this.positions.set(this.folder,this.lane.scrollTop);
        this.folder=next;
        this.refresh();
        if(changed&&!restore){
            const heading=document.getElementById('type-notes-heading');
            this.lane.scrollTop=this.positions.get(next)??(this.lane.scrollTop+heading.getBoundingClientRect().top-this.lane.getBoundingClientRect().top);
            this.gui.onStateChange();
        }
    }
    get newRowFolder(){return this.folder??this.gui.folders.destination;}
    refresh(){
        const manager=this.gui.folders, folders=manager.folders;
        if(this.folder && !folders.has(this.folder))this.folder='';
        const counts=new Map(),rows=this.gui.getInhabitatArray();
        let visible=0,sorted=false;
        for(const [i,input] of rows.entries()){
            const id=input.dataset.folder||'',row=input.parentElement;
            const shown=this.folder===null||id===this.folder;
            row.hidden=!shown;
            row.querySelector('.inhabitat-modify').dataset.rowNumber=i+1;
            if(shown)visible++;
            counts.set(id,(counts.get(id)||0)+1);
            const rank=manager.ranks.get(input);
            if(shown && this.folder!==null && rank!==undefined)sorted=true;
            row.style.order=this.folder===null||rank===undefined?'':String(rank);
        }
        this.gui.inhabitList.toggleAttribute('data-file-order',sorted);
        const options=[new Option('全部证明','all'),new Option('根目录','f:')];
        const entries=[...folders.values()].map(f=>({f,path:manager.path(f.id).map(p=>p.name).join(' / ')}));
        entries.sort((a,b)=>a.path.localeCompare(b.path,'zh-CN'));
        const children=[];
        for(const {f,path} of entries){
            options.push(new Option(path,'f:'+f.id));
            if(f.parent!==this.folder)continue;
            const button=document.createElement('button');
            button.type='button';button.textContent='▸ '+f.name+'（'+(counts.get(f.id)||0)+'）';
            button.title='打开文件夹 '+path;button.onclick=()=>this.open(f.id);
            children.push(button);
        }
        this.select.replaceChildren(...options);
        this.select.value=this.folder===null?'all':'f:'+this.folder;
        this.up.hidden=!this.folder;
        this.children.replaceChildren(...children);this.children.hidden=!children.length;
        this.empty.hidden=visible>0||!folders.size;
        this.gui.refreshNotebookSearch?.();
    }
    dispose(){this.observer.disconnect();}
}
