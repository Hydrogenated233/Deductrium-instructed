function make(tag,text){
    const el=document.createElement(tag);
    if(text)el.textContent=text;
    return el;
}
function action(label,run){
    const button=make('button',label);
    button.type='button';button.onclick=run;return button;
}
export class TypeFolders{
    folders=new Map();
    active='';
    destination='';
    ranks=new WeakMap();
    selection=new Set();
    anchor=null;
    cutRows=[];
    scrollByFolder=new Map();
    constructor(gui){
        this.gui=gui;
        const bar=document.getElementById('type-search')?.parentElement;
        if(!bar)return;
        this.dialog=make('dialog');this.dialog.className='type-folders';
        this.dialog.setAttribute('aria-label','类型证明目录');
        this.openButton=action('整理证明',()=>{
            const lane=this.gui.inhabitList.closest('.lane-scroll');
            const rect=lane.getBoundingClientRect();
            const row=document.elementFromPoint(rect.left+rect.width/2,rect.top+12)?.closest('#inhabit-list>.wrapper');
            const input=row?.querySelector('.type-source');
            this.dialog.showModal();
            this.visit(this.gui.folderView?.folder??input?.dataset.folder??(input?'':this.active));
            if(input)this.rowButtons.get(input)?.scrollIntoView({block:'nearest'});
        });
        bar.append(this.openButton);bar.after(this.dialog);
    }
    snapshot(){
        const files=this.gui.getInhabitatArray();
        const viewFolder=this.gui.folderView?this.gui.folderView.folder:'';
        if(!this.folders.size&&!files.some(el=>this.ranks.has(el))&&viewFolder==='')return;
        const result={folders:[...this.folders.values()],rows:files.map(input=>input.dataset.folder||null)};
        if(this.destination)result.destination=this.destination;
        if(viewFolder!=='')result.viewFolder=viewFolder;
        if(files.some(el=>this.ranks.has(el)))result.ranks=files.map(el=>this.ranks.get(el)??null);
        return result;
    }
    restore(data){
        this.folders.clear();this.active='';this.destination='';this.selection.clear();this.anchor=null;
        this.ranks=new WeakMap();
        this.cutRows=[];
        this.scrollByFolder.clear();
        this.renderedFolder=undefined;
        if(!Array.isArray(data?.folders)||!Array.isArray(data.rows)){
            for(const el of this.gui.getInhabitatArray())delete el.dataset.folder;
            this.gui.folderView?.open('',{restore:true});
            this.updateDestination();
            return;
        }
        let count;
        do{
            count=this.folders.size;
            for(const f of data.folders){
                if(typeof f?.id!=='string'||!f.id||typeof f.name!=='string'||!f.name.trim()||this.folders.has(f.id))continue;
                if(f.parent!==''&&!this.folders.has(f.parent))continue;
                this.folders.set(f.id,{id:f.id,name:f.name,parent:f.parent});
            }
        }while(count!==this.folders.size);
        if(this.folders.has(data.destination))this.destination=data.destination;
        this.gui.getInhabitatArray().forEach((input,i)=>{
            if(this.folders.has(data.rows[i]))input.dataset.folder=data.rows[i];
            else delete input.dataset.folder;
            if(Number.isSafeInteger(data.ranks?.[i]))this.ranks.set(input,data.ranks[i]);
        });
        const viewFolder=data.viewFolder===null||this.folders.has(data.viewFolder)?data.viewFolder:'';
        this.gui.folderView?.open(viewFolder,{restore:true});
        this.updateDestination();
    }
    path(id){
        const result=[];
        for(let f=this.folders.get(id);f;f=this.folders.get(f.parent))result.unshift(f);
        return result;
    }
    files(id){
        return this.gui.getInhabitatArray().filter(el=>el.value.trim()&&(el.dataset.folder||'')===id)
            .sort((a,b)=>(this.ranks.get(a)??Infinity)-(this.ranks.get(b)??Infinity));
    }
    move(id,before,folderId=this.draggedFolder,chosen=this.files(this.active).filter(el=>this.selection.has(el))){
        if(id&&!this.folders.has(id))return;
        if(folderId){
            const folder=this.folders.get(folderId);
            if(!folder||this.path(id).includes(folder))return '不能移入当前目录或它的子目录。';
            if([...this.folders.values()].some(f=>f!==folder&&f.parent===id&&f.name===folder.name))return '目标目录已有同名文件夹。';
            folder.parent=id;
        }else{
            if(!chosen.length)return;
            const target=this.files(id).filter(el=>!chosen.includes(el));
            const position=before?target.indexOf(before):-1;
            target.splice(position<0?target.length:position,0,...chosen);
            target.forEach((el,i)=>{el.dataset.folder=id;this.ranks.set(el,i)});
        }
        this.draggedFolder=null;this.dragging=false;
        this.selection.clear();this.anchor=null;this.changed();this.render();
    }
    changed(){
        this.gui.folderView?.refresh();
        this.gui.onStateChange();
    }
    visit(id){
        this.active=id;this.selection.clear();this.anchor=null;this.render();
        if(this.dialog.open)this.dialog.querySelector('.type-folder-files').focus({preventScroll:true});
    }
    updateDestination(){
        const target=this.path(this.destination).map(f=>f.name).join(' / ');
        if(!this.openButton)return;
        this.openButton.title=target?'在“全部证明”中新增的行将归入 '+target:'新建文件夹、归档和整理证明行';
    }
    entry(label,id,child=false){
        const btn=action(label,()=>this.visit(id));
        if(child){
            btn.draggable=true;
            btn.ondragstart=e=>{
                this.dragging=true;this.draggedFolder=id;
                e.dataTransfer.effectAllowed='move';e.dataTransfer.setData('text/plain',this.folders.get(id).name);
            };
            btn.ondragend=()=>{this.dragging=false;this.draggedFolder=null};
        }
        btn.ondragover=e=>{if(this.dragging){e.preventDefault();e.dataTransfer.dropEffect='move'}};
        btn.ondrop=e=>{if(this.dragging){e.preventDefault();const error=this.move(id);this.dragging=false;this.draggedFolder=null;
            if(error)this.dialog.querySelector('output').textContent=error}};
        return btn;
    }
    reveal(input){
        this.dialog.close();
        if(this.gui.folderView?.folder!=null)this.gui.folderView.open(input.dataset.folder||'');
        const row=input.parentElement;
        row.scrollIntoView({block:'center'});
        row.querySelector('.type-expand')?.focus({preventScroll:true});
    }
    render(){
        const d=this.dialog;
        const previous=d.querySelector('.type-folder-files');
        if(previous&&this.renderedFolder!==undefined)this.scrollByFolder.set(this.renderedFolder,previous.scrollTop);
        this.renderedFolder=this.active;
        d.replaceChildren();
        this.updateDestination();
        const header=make('header'),title=make('h3','类型证明目录');
        header.append(title,action('关闭',()=>d.close()));
        const nav=make('nav');
        nav.append(this.entry('根目录',''));
        for(const f of this.path(this.active))nav.append(document.createTextNode(' / '),this.entry(f.name,f.id));
        const controls=make('div');controls.className='type-folder-controls';
        const input=make('input');input.placeholder='文件夹名称';input.setAttribute('aria-label',input.placeholder);
        const message=make('output');message.ariaLive='polite';
        const saveName=(rename=false)=>{
            const name=input.value.trim();
            if(!name){input.focus();return}
            const parent=rename?this.folders.get(this.active)?.parent:this.active;
            if([...this.folders.values()].some(f=>f.parent===parent&&f.name===name&&(!rename||f.id!==this.active))){
                message.textContent='这里已经有同名文件夹。';return;
            }
            if(rename)this.folders.get(this.active).name=name;
            else{
                let n=this.folders.size+1;
                while(this.folders.has('f'+n))n++;
                const id='f'+n;
                this.folders.set(id,{id,name,parent});
            }
            this.changed();this.render();
        };
        controls.append(input,action('新建文件夹',()=>saveName()));
        if(this.active)controls.append(action('当前目录改名',()=>saveName(true)));
        const here=this.active;
        controls.append(action('在工作区打开',()=>{
            d.close();
            this.gui.folderView?.open(here);
        }));
        if(here!==this.destination){
            controls.append(action('新证明默认存到这里',()=>{
                this.destination=here;this.changed();this.render();
            }));
        }else controls.append(make('small','新证明的默认目录'));
        if(here)controls.append(action('解散文件夹',()=>{
            const folder=this.folders.get(here);
            const children=[...this.folders.values()].filter(f=>f.parent===here);
            const existing=new Set([...this.folders.values()].filter(f=>f.parent===folder.parent&&f.id!==here).map(f=>f.name));
            if(children.some(f=>existing.has(f.name))){
                message.textContent='上一级已有同名子目录。请先给子目录改名。';return;
            }
            if(!window.confirm('移除「'+folder.name+'」？里面的证明和子目录会移到上一级。'))return;
            const parentFiles=this.files(folder.parent);
            const contents=this.files(here);
            for(const el of this.gui.getInhabitatArray()){
                if(el.dataset.folder===here)el.dataset.folder=folder.parent;
            }
            [...parentFiles,...contents].forEach((el,index)=>this.ranks.set(el,index));
            for(const child of children)child.parent=folder.parent;
            if(this.destination===here)this.destination=folder.parent;
            this.folders.delete(here);
            if(this.gui.folderView?.folder===here)this.gui.folderView.open(folder.parent,{restore:true});
            this.changed();this.visit(folder.parent);
        }));
        input.onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();saveName()}};
        const destination=make('select');destination.setAttribute('aria-label','目标文件夹');
        destination.add(new Option('未归档',''));
        for(const id of this.folders.keys())destination.add(new Option(this.path(id).map(f=>f.name).join(' / '),id));
        const move=action('移动所选',()=>this.move(destination.value));
        controls.append(destination,move);
        if(here){
            destination.value=this.folders.get(here).parent;
            controls.append(action('移动当前文件夹',()=>{
                const error=this.move(destination.value,undefined,here);
                if(error)message.textContent=error;
            }));
        }
        const children=make('div');children.className='type-folder-children';
        for(const f of this.folders.values())if(f.parent===this.active)children.append(this.entry('▸ '+f.name,f.id,true));
        const index=new Map(this.gui.getInhabitatArray().map((el,i)=>[el,i]));
        const rows=this.files(here).map(el=>({el,i:index.get(el)}));
        const list=make('div');list.className='type-folder-files';list.tabIndex=0;
        list.setAttribute('role','listbox');list.setAttribute('aria-label','证明行');list.setAttribute('aria-multiselectable','true');
        const search=make('input');
        search.type='search';
        search.placeholder='筛选当前目录的证明';
        search.setAttribute('aria-label',search.placeholder);
        let matches=rows;
        const buttons=this.rowButtons=new Map();
        const remove=action('删除所选证明行',()=>{
            if(!this.selection.size||!window.confirm('删除这 '+this.selection.size+' 行证明？后面用过这些定义的行将重新检查。'))return;
            const all=this.gui.getInhabitatArray();
            const first=all.findIndex(el=>this.selection.has(el));
            for(const el of all.reverse())if(this.selection.has(el)){el.value='';el.onblur({batch:true})}
            // A removed suffix can have renamed variables in a surviving definition.
            const remaining=this.gui.getInhabitatArray();
            const next=remaining[first]??remaining[this.gui.firstDeferredRow()];
            if(next)this.gui.invalidateAfter?.(next);
            this.selection.clear();this.anchor=null;this.changed();this.render();
        });
        controls.append(remove);
        const refresh=()=>{
            for(const [el,button] of buttons)button.setAttribute('aria-selected',String(this.selection.has(el)));
            move.disabled=remove.disabled=!this.selection.size;
            message.textContent='显示 '+matches.length+' / '+rows.length+' 行，已选 '+this.selection.size+' 行';
        };
        for(const [position,{el,i}] of rows.entries()){
            const line=action((i+1)+'　'+el.value, e=>{
                if(e.shiftKey&&this.anchor!==null){
                    if(!e.ctrlKey&&!e.metaKey)this.selection.clear();
                    for(const {el} of rows.slice(Math.min(position,this.anchor),Math.max(position,this.anchor)+1).filter(row=>!buttons.get(row.el).hidden))this.selection.add(el);
                }else{
                    const toggle=e.ctrlKey||e.metaKey;
                    if(!toggle)this.selection.clear();
                    if(toggle&&this.selection.has(el))this.selection.delete(el);
                    else this.selection.add(el);
                    this.anchor=position;
                }
                refresh();
            });
            line.setAttribute('role','option');line.title=el.value;
            line.ondblclick=()=>this.reveal(el);
            line.draggable=true;
            line.ondragstart=e=>{
                if(!this.selection.has(el)){this.selection.clear();this.selection.add(el);refresh()}
                this.dragging=true;this.draggedFolder=null;e.dataTransfer.effectAllowed='move';e.dataTransfer.setData('text/plain',el.value);
            };
            line.ondragend=()=>{this.dragging=false};
            line.ondragover=e=>{
                if(!this.dragging||this.draggedFolder||this.selection.has(el))return;
                e.preventDefault();line.classList.add('type-drop-before');e.dataTransfer.dropEffect='move';
            };
            line.ondragleave=()=>line.classList.remove('type-drop-before');
            line.ondrop=e=>{
                if(!this.dragging||this.draggedFolder||this.selection.has(el))return;
                e.preventDefault();this.move(here,el);
            };
            buttons.set(el,line);list.append(line);
        }
        search.oninput=()=>{
            const query=search.value.trim().toLowerCase();
            matches=rows.filter(({el})=>el.value.toLowerCase().includes(query));
            const visible=new Set(matches.map(({el})=>el));
            for(const [el,button] of buttons){
                button.hidden=!visible.has(el);
                button.style.display=button.hidden?'none':'';
                if(button.hidden)this.selection.delete(el);
            }
            this.anchor=null;
            refresh();
        };
        list.onkeydown=e=>{
            if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='a'){
                e.preventDefault();this.selection=new Set(matches.map(({el})=>el));refresh();
            }
            if(e.key==='Delete'&&this.selection.size){e.preventDefault();remove.click()}
            if(e.key==='Enter'&&e.target===list&&this.selection.size===1){
                e.preventDefault();this.reveal([...this.selection][0]);
            }
        };
        d.onkeydown=e=>{
            if(!(e.ctrlKey||e.metaKey)||e.target.closest('input, select, textarea'))return;
            const key=e.key.toLowerCase();
            if(key==='x'&&this.selection.size){
                e.preventDefault();
                this.cutRows=this.files(here).filter(el=>this.selection.has(el));
                message.textContent='已剪切 '+this.cutRows.length+' 行，可进入目标目录后粘贴。';
            }
            if(key==='v'&&this.cutRows.length){
                e.preventDefault();
                const current=new Set(this.gui.getInhabitatArray());
                const chosen=this.cutRows.filter(el=>current.has(el));
                this.cutRows=[];
                if(chosen.length){
                    this.move(here,undefined,null,chosen);
                    d.querySelector('.type-folder-files')?.focus({preventScroll:true});
                }
            }
        };
        refresh();
        const help=make('small','双击查看原行。Ctrl 或 ⌘ 多选，Shift 连选。Ctrl 或 ⌘ + X / V 可跨目录剪切和粘贴。拖到文件夹可归档，拖到另一行可调整目录内的显示顺序。行号始终对应证明的检查顺序。');
        d.append(header,nav,controls,children,help,search,list,message);
        list.scrollTop=this.scrollByFolder.get(here)??0;
    }
}
