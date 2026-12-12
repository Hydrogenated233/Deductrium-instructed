import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {readTypeFolders,writeTypeFolders} from '../../guided/engine/tt/folder-save.js';

const root=new URL('../../',import.meta.url);
const folders=[{id:'f1',parent:'',name:'例子'}],global=[[],0,0,0,0,[],15];
const marked=writeTypeFolders(global,{folders,rows:['f1',null,'f1','f1']},JSON.stringify(['x','y','x','z']));
const rootOnly={folders:[],rows:[null,null],ranks:[1,0]};
const rootMarked=writeTypeFolders(global,rootOnly,JSON.stringify(['x','y']));
assert.deepEqual(readTypeFolders([...rootMarked[0]],JSON.stringify(['x','y'])),rootOnly);
for(const viewFolder of ['f1',null]){
    const saved={folders:viewFolder?folders:[],rows:[null],viewFolder};
    const marked=writeTypeFolders(global,saved,'["x"]');
    assert.deepEqual(readTypeFolders([...marked[0]],'["x"]'),saved);
}
for(const [terms,expected] of [
    [['z','x','y','x'],['f1','f1',null,'f1']],
    [['x','x','x','z','new'],[null,null,null,'f1',null]],
    [['y','edited'],[null,null]]
]){
    const flags=[...marked[0]],meta=readTypeFolders(flags,JSON.stringify(terms));
    assert.deepEqual(meta,{folders,rows:expected});assert(!flags.length);
}
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const browser=await chromium.launch();
const html=(await readFile(new URL('guided/workbench.html',root),'utf8')).replace('<script type="module" src="engine/bridge.js"></script>','');
try{
    const page=await browser.newPage();
    await page.route('http://types.test/**',route=>{
        const path=new URL(route.request().url()).pathname;
        if(path==='/')return route.fulfill({body:html,contentType:'text/html;charset=utf-8'});
        if(!['/guided/engine/','/original/deductrium-main/js/'].some(dir=>path.startsWith(dir))||!path.endsWith('.js'))return route.fulfill({status:404,body:''});
        return route.fulfill({path:fileURLToPath(new URL(path.slice(1),root)),contentType:'text/javascript'});
    });
    await page.goto('http://types.test/');
    const run=async function([creative,saved]){
        const {TTGui}=await import('/guided/engine/tt/gui.js');
        const {SavesParser}=await import('/guided/engine/tt/savesparser.js');
        const gui=new TTGui(creative,true),saves=new SavesParser();
        gui.updateTypeList(gui.unlockedTypes);
        for(const row of gui.getInhabitatArray())row.parentElement.remove();
        const lines=[];
        const check=row=>{
            row.onblur({batch:true});
            const valid=!row.parentElement.matches('.error,.infering');
            lines.push({source:row.value,valid,judge:row.dataset.judge,
                message:valid?'':row.nextElementSibling.textContent});
        };
        const enter=source=>{
            gui.updateInhabitList();
            const row=gui.getInhabitatArray().at(-1);
            row.value=source;check(row);
        };
        if(saved){
            saves.deserialize(gui,saved);
            for(const row of gui.getInhabitatArray())check(row);
        }else{
            enter('true : True');
            enter('0b : nat');
            if(creative){
                enter('succ 0 ≡ 1');
                enter('rflx := refl ?x');
                enter('rflx : 3=3');
                enter('rflx : 0b=0b');
                enter('rflx : 0=1');
                enter('_ : False');
            }
        }
        const goal=gui.queryType('True');
        const filter=document.querySelector('.type-rule-filter input');
        filter.value='ind_S1';filter.dispatchEvent(new Event('input'));
        const shelf=[...document.querySelectorAll('.type-rule-family')].filter(e=>!e.hidden).map(e=>e.querySelector('summary').textContent);
        window.typeGui=gui;
        return {goal,lines,shelf,saved:saves.serialize(gui)};
    };
    const runPage=(creative,saved)=>page.evaluate(run,[creative,saved]);
    const locked=await runPage(false);
    assert(locked.goal&&locked.lines[0].judge==='course'&&locked.lines[0].valid&&!locked.lines[1].valid&&!locked.shelf.length);
    const lockedLiteral=await page.evaluate(async()=>{
        const gui=window.typeGui;
        gui.updateInhabitList();
        const row=gui.getInhabitatArray().at(-1);
        row.value='7';row.onblur({batch:true});
        // Even a row preview accidentally marked valid cannot grant a theorem.
        const rejected=row.parentElement.classList.contains('error');
        row.parentElement.classList.remove('error','infering');
        return [rejected,gui.queryType('nat')];
    });
    assert.deepEqual(lockedLiteral,[true,false]);
    await page.reload();
    const full=await runPage(true);
    assert.deepEqual(full.lines.map(row=>row.valid),[true,false,true,false,true,true,false,false],JSON.stringify(full.lines));
    assert.equal(full.lines[2].source,'succ 0 === 1');
    assert(full.shelf.length===1&&full.shelf[0].startsWith('S1'));
    const universeExample=await page.evaluate(()=>{
        const gui=window.typeGui;
        const sources=['(True~=Bool) : U','(True=Bool) : U1','(True~=Bool)~=(True=Bool)','(LiftU (True~=Bool) ~= (True=Bool)) : U1'];
        return sources.map(source=>{
            gui.updateInhabitList();
            const input=gui.getInhabitatArray().at(-1);
            input.value=source;input.onblur({batch:true});
            return {source,valid:!!input.verifiedAst,error:input.parentElement.textContent.slice(-150)};
        });
    });
    assert.deepEqual(universeExample.map(row=>row.valid),[true,true,false,true],JSON.stringify(universeExample));
    await page.reload();
    const restored=await runPage(true,full.saved);
    assert.deepEqual(restored.lines,full.lines);
    const folders=await page.evaluate(()=>{
        const gui=window.typeGui,manager=gui.folders;
        manager.openButton.click();
        const find=text=>[...manager.dialog.querySelectorAll('button')].find(b=>b.textContent===text);
        const name=manager.dialog.querySelector('input');
        name.value='等式';find('新建文件夹').click();
        const files=manager.dialog.querySelectorAll('[role=option]');
        files[2].click();
        files[5].dispatchEvent(new MouseEvent('click',{bubbles:true,shiftKey:true}));
        const destination=manager.dialog.querySelector('select');
        destination.selectedIndex=1;find('移动所选').click();
        const data=manager.snapshot();
        find('▸ 等式').click();
        const members=[...manager.dialog.querySelectorAll('[role=option]')].map(b=>b.textContent);
        manager.restore(data);
        return {members,data,restored:manager.snapshot(),order:gui.getInhabitatArray().map(el=>el.value)};
    });
    assert.equal(folders.members.length,4);assert.deepEqual(folders.data,folders.restored);
    assert.deepEqual(folders.order,JSON.parse(full.saved));
    const normal=await page.evaluate(()=>{
        const gui=window.typeGui;
        gui.folders.dialog.close();
        gui.getInhabitatArray()[2].parentElement.querySelector('.type-expand').click();
        const button=[...document.querySelectorAll('#type-editor button')].find(b=>b.textContent==='查看归约');
        button.click();
        return document.querySelector('.tt-normal-form').textContent;
    });
    assert.equal(normal,'1 ≡ 1');
    const unresolved=await page.evaluate(()=>{
        const gui=window.typeGui;
        document.getElementById('type-editor').close();
        for(const source of ['missing := ?p : False','missing : False']){
            gui.updateInhabitList();
            const input=gui.getInhabitatArray().at(-1);
            input.value=source;input.onblur({batch:true});
        }
        return gui.queryType('False');
    });
    assert.equal(unresolved,false,'一个未解的证明空位不能通过两次定义变成证明');
    await page.reload();
    const retained=await page.evaluate(async()=>{
        const {TTGui}=await import('/guided/engine/tt/gui.js');
        const gui=new TTGui(true,true);
        gui.updateTypeList(gui.unlockedTypes);
        for(const row of gui.getInhabitatArray())row.parentElement.remove();
        function enter(source){
            gui.updateInhabitList();
            const row=gui.getInhabitatArray().at(-1);
            row.value=source;row.onblur({batch:true});return row;
        }
        const source=enter('k := 0b');
        enter('alias := k');enter('alias : Bool');
        const before=gui.queryType('Bool');
        source.value='k := refl ?x';source.onblur({batch:true});
        enter('k : Bool');
        const after=gui.queryType('Bool');
        enter('k : 3=3');
        const instance=gui.queryType('3=3');
        enter('keep := ua (id2eqv (refl Bool)) : Bool=Bool');
        const allowed=gui.queryType('Bool=Bool');
        gui.disableAxiom('ua');gui.updateTypeList(gui.unlockedTypes);
        const blocked=gui.queryType('Bool=Bool');
        return [before,after,instance,allowed,blocked];
    });
    assert.deepEqual(retained,[true,false,true,true,false],'旧定义类型、别名和禁用公理的证据不得留在缓存中');
    await page.reload();
    const original=await page.evaluate(async saved=>{
        const {TTGui}=await import('/original/deductrium-main/js/tt/gui.js');
        const {SavesParser}=await import('/original/deductrium-main/js/tt/savesparser.js');
        document.getElementById('inhabit-list').hidden=true;
        const gui=new TTGui(true,true);
        document.activeElement.blur();
        gui.updateTypeList(gui.unlockedTypes);
        new SavesParser().deserialize(gui,saved);
        const rows=gui.getInhabitatArray();
        for(const input of rows)input.onblur({});
        return {terms:rows.map(row=>row.value),valid:rows.map(row=>!row.parentElement.matches('.error,.infering')),
            nat:gui.queryType('3=3'),bool:gui.queryType('0b=0b')};
    },full.saved);
    assert.deepEqual(original.terms,JSON.parse(full.saved));
    assert(original.nat&&original.bool,JSON.stringify(original));
    console.log('Original kernel checked assertions, conversion, legacy inference, lock scope, rule filters, range filing, dependency order and restored rows.');
}finally{await browser.close()}
