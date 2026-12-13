// Run with node tools/engine/check-template-instances.mjs (optional PLAYWRIGHT_PACKAGE).
import {readFile} from 'node:fs/promises';
import {createRequire} from 'node:module';
import assert from 'node:assert/strict';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const root=new URL('../../',import.meta.url);
const browser=await chromium.launch({headless:true});
try {
    for (const [html,base] of [
        ['original/deductrium-20261212/deductrium-main/index.html','./js/tt/'],
        ['guided/workbench.html','./engine/tt/']
    ]) {
        const page=await browser.newPage();
        // Use each shipped TTGui with its own DOM, without starting a game or loading a save.
        await page.route('**/*',async route=>{
            const file=new URL(route.request().url()).pathname.slice(1);
            if(file!==html&&!file.endsWith('.js'))return route.abort();
            const text=await readFile(new URL(file,root),'utf8');
            if(file===html)return route.fulfill({contentType:'text/html; charset=utf-8',
                body:text.replace(/<script\b[^>]*>[\s\S]*?<\/script>/g,'')});
            await route.fulfill({contentType:'text/javascript; charset=utf-8',body:text});
        });
        await page.goto('http://localhost/'+html);
        const results=await page.evaluate(async base=>{
            const {TTGui}=await import(base+'gui.js');
            const {ASTParser}=await import(base+'astparser.js');
            const gui=new TTGui(true,true), parser=new ASTParser(), core=gui.core;
            gui.skipRendering=false;
            gui.updateTypeList(gui.unlockedTypes);
            function edit(source) {
                const row=gui.getInhabitatArray().at(-1);
                row.value=source;
                if(row===document.activeElement)row.blur();
                else row.onblur({});
                return row.parentElement;
            }
            const defs=['id := Lx:_,x','same := Lx:?a,Ly:?a,x','r := refl _','p := refl ?x'];
            for(const def of defs) {
                if(!edit(def).classList.contains('infering'))throw Error(def);
                gui.updateInhabitList();
            }
            const names=new Set(defs.map(s=>s.split(' ')[0]));
            gui.getHottDefCtxt(gui.getInhabitatArray().length);
            function accepts(source,expand) {
                const ast=parser.parse(source);
                if(expand)core.expandDef(ast,[],names);
                try {core.checkType(ast,[],false);return true;}
                catch {return false;}
            }
            // Edit only the last row so a previous answer cannot satisfy the next query.
            const rows=[];
            function test(term,goal,valid,legacy=valid) {
                const source=term+' : '+goal;
                const cached=accepts(source,false), expanded=accepts(source,true);
                const checked=!edit(source).matches('.error,.infering');
                rows.push({source,valid,legacy,cached,expanded,checked,
                    first:gui.queryType(goal),again:gui.queryType(goal)});
            }
            test('id id true','True',true,false);
            test('id id 0','True',false);
            test('id id true','True',true,false);
            test('(id true,id 0)','True X nat',true,false);
            // A caller's ?0 may be solved before notebook expansion. Exercise the raw tree too.
            const caller='(id true,(Lx:?0,x) 0) : True X nat';
            if(accepts(caller,true)!==(base==='./engine/tt/'))throw Error(caller);
            test('(same true true,same 0 1)','True X nat',true,false);
            test('same true 0','True',false);
            test('(r,r)','(eq 0 0) X (eq 1 1)',true,false);
            test('(p,p)','(eq 0 0) X (eq 1 1)',true,false);
            test('(p,p)','(eq 0 1) X (eq 1 1)',false);
            test('(id 1,id 0)','nat X nat',true);
            test('La:U,Lx:a,x','Pa:U,Px:a,a',true);
            test('refl 1','eq (succ 0) 1',true);
            for(const s of ['A := _ : U','v := true : A','q := _ : False']) {
                if(edit(s).classList.contains('error'))throw Error(s);
                gui.updateInhabitList();
            }
            for(const s of ['v : False','id v : False','q : False']) {
                if(!edit(s).matches('.error,.infering')||gui.queryType('False'))throw Error(s);
            }
            return rows;
        },base);
        for(const {source,valid,legacy,cached,expanded,checked,first,again} of results) {
            // Historical type-cache imports already freshened parameters. Body expansion did not.
            const expected=base==='./js/tt/'?legacy:valid;
            assert.equal(cached,valid,html+' cached '+source);
            assert.deepEqual({expanded,checked,first,again},
                {expanded:expected,checked:expected,first:expected,again:expected},html+' '+source);
        }
        await page.close();
        console.log(html,'template checks passed');
    }
} finally {await browser.close();}
