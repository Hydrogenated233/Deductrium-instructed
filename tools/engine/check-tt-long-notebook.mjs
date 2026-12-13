import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {readFile} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';

const guided=new URL('../../guided/',import.meta.url);
const html=(await readFile(new URL('workbench.html',guided),'utf8'))
    .replace('<script type="module" src="engine/bridge.js"></script>','');
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const browser=await chromium.launch();
try{
    const page=await browser.newPage({viewport:{width:1100,height:830}});
    const errors=[];
    page.on('pageerror',error=>errors.push(String(error)));
    await page.route('http://types.test/**',route=>{
        const path=new URL(route.request().url()).pathname.slice(1);
        if(!path)return route.fulfill({body:html,contentType:'text/html;charset=utf-8'});
        if(!/^(?:(?:styles\/(?:workbench|theme)|engine\/original)\.css|app\/theme\.js|engine\/[\w./-]+\.js)$/.test(path))return route.fulfill({status:404,body:''});
        return route.fulfill({path:fileURLToPath(new URL(path,guided))});
    });
    await page.goto('http://types.test/');
    const times=await page.evaluate(async()=>{
        const {TTGui}=await import('/engine/tt/gui.js');
        const {SavesParser}=await import('/engine/tt/savesparser.js');
        document.getElementById('panel-1').classList.remove('show');
        const panel=document.getElementById('panel-2');
        const start=performance.now();
        const gui=window.gui=new TTGui(true,true);
        const sources=Array.from({length:800},(_,i)=>'Lrow'+i+'z:True.'+'Lx:True.'.repeat(8)+'true');
        sources[699]='Pquant:True,True';
        new SavesParser().deserialize(gui,JSON.stringify(sources));
        for(const input of gui.getInhabitatArray())gui.markRowPending(input);
        const prepared=performance.now();
        panel.classList.add('show');
        gui.updateTypeList(gui.unlockedTypes);
        const shelf=performance.now();
        for(const input of gui.getInhabitatArray())input.onblur({batch:true});
        return {draft:Math.round(prepared-start),shelf:Math.round(shelf-prepared),
            proofs:Math.round(performance.now()-shelf)};
    });
    const rows=page.locator('#inhabit-list>.wrapper');
    const previews=page.locator('#inhabit-list .inhabitat-div:has(.tt-ast-node)');
    await page.waitForSelector('#inhabit-list .tt-ast-node');
    assert.equal(await rows.count(),800);
    assert(await previews.count()<50,'Only nearby rows should have a rich preview');
    assert.equal(await page.locator('#inhabit-list .type-source-colors').count(),0);

    const search=page.locator('#type-search');
    await search.fill('row700z');
    await rows.nth(700).locator('.tt-ast-node').first().waitFor();
    await rows.first().locator('.tt-ast-node').first().waitFor({state:'detached'});
    assert(await rows.nth(700).evaluate(row=>row.classList.contains('type-match')));
    assert(await previews.count()<50,'Scrolling should release far-away rich previews');
    const shown=rows.nth(700).locator('.inhabitat-div');
    await shown.click();
    const input=rows.nth(700).locator('textarea');
    assert(await input.evaluate(element=>element===document.activeElement));
    assert.equal(await rows.nth(700).locator('.type-source-colors').count(),1);
    await input.fill('true : True');
    await input.press('Enter');
    await shown.locator('.tt-ast-node').first().waitFor();
    assert.equal(await rows.nth(700).locator('.type-source-colors').count(),0);
    assert(await page.evaluate(()=>gui.queryType('True',true)));
    const quantified=rows.nth(699).locator('.inhabitat-div');
    await quantified.getByText('Π',{exact:true}).waitFor();
    await page.evaluate(()=>{
        gui.displayPi=false;
        gui.updateTypeList(gui.unlockedTypes);
    });
    await quantified.getByText(')→',{exact:true}).waitFor();
    await quantified.evaluate(preview=>{
        const range=document.createRange();
        range.selectNodeContents(preview);
        document.getSelection().removeAllRanges();
        document.getSelection().addRange(range);
        preview.closest('.lane-scroll').scrollTop=0;
    });
    await rows.first().locator('.tt-ast-node').first().waitFor();
    assert(await quantified.evaluate(preview=>document.getSelection().getRangeAt(0).intersectsNode(preview)));
    assert(await quantified.locator('.tt-ast-node').count()>0);
    await page.evaluate(()=>document.getSelection().removeAllRanges());
    await quantified.locator('.tt-ast-node').first().waitFor({state:'detached'});
    const proofRow=rows.nth(700);
    const proofSource=Array(25).fill('True').join('->');
    await shown.click();
    await input.fill(proofSource);
    await input.press('Enter');
    const prove=proofRow.getByRole('button',{name:/证明此命题/});
    const notes=page.locator('#type-notes-scroll');
    const assistant=page.locator('#tactic-list');
    const command=page.locator('#tactic-input');
    const toggle=page.locator('#type-jump-tactic');
    for(const [width,height] of [[1100,830],[390,640]]){
        await page.setViewportSize({width,height});
        await proofRow.evaluate(row=>{
            const scroll=row.closest('#type-notes-scroll');
            scroll.scrollTop+=row.getBoundingClientRect().top-scroll.getBoundingClientRect().top-8;
        });
        await prove.waitFor();
        const savedScroll=await notes.evaluate(element=>element.scrollTop);
        assert(savedScroll>1000,'The proof must start in the lower part of the notebook');
        await prove.click();
        await command.waitFor();
        assert.equal(await notes.evaluate(element=>element.scrollTop),savedScroll);
        for(let i=0;i<18;i++){
            await command.fill('intro h'+i);
            await command.press('Enter');
            assert.equal(await page.locator('#tactic-errmsg').textContent(),'');
        }
        const metrics=await page.evaluate(()=>{
            const box=selector=>document.querySelector(selector).getBoundingClientRect();
            const visible=({top,bottom,height})=>top>=-1&&bottom<=innerHeight+1&&height>0;
            const notebook=box('#type-notes-scroll');
            const history=box('#tactic-list');
            const target=box('#inhabit-list>.wrapper:nth-of-type(701)');
            return {
                visible:visible(notebook)&&visible(history)&&visible(box('#tactic-input')),
                separate:history.bottom<=notebook.top||notebook.bottom<=history.top,
                targetVisible:target.top>=notebook.top-1&&target.bottom<=notebook.bottom+1,
            };
        });
        assert.deepEqual(metrics,{visible:true,separate:true,targetVisible:true},`Type proof view at ${width}×${height}`);
        assert.equal(await notes.evaluate(element=>element.scrollTop),savedScroll);
        const historyEnd=await assistant.evaluate(element=>{
            element.scrollTop=element.scrollHeight;
            return element.scrollTop;
        });
        assert(historyEnd>0,'A long proof should scroll within the assistant');
        assert.equal(await notes.evaluate(element=>element.scrollTop),savedScroll);
        await notes.evaluate(element=>{element.scrollTop+=32;});
        const scrolledNotes=await notes.evaluate(element=>element.scrollTop);
        assert(scrolledNotes>savedScroll);
        assert.equal(await assistant.evaluate(element=>element.scrollTop),historyEnd);
        await command.fill('intro h18');
        await toggle.click();
        await command.waitFor({state:'hidden'});
        await toggle.click();
        assert.equal(await command.inputValue(),'intro h18');
        assert.equal(await notes.evaluate(element=>element.scrollTop),scrolledNotes);
        await command.press('Enter');
        for(const tactic of ['intro h19 h20 h21 h22 h23','exact h0','qed']){
            await command.fill(tactic);
            await command.press('Enter');
            assert.equal(await page.locator('#tactic-errmsg').textContent(),'');
        }
        await command.waitFor({state:'hidden'});
        assert.equal(await notes.evaluate(element=>element.scrollTop),scrolledNotes);
        assert.match(await rows.last().locator('textarea').inputValue(),/:True/);
    }
    await page.evaluate(()=>gui.disposePresentation());
    assert.deepEqual(errors,[]);
    console.log('800-row notebook draft, rule shelf and proof passes (ms)',times);
}finally{
    await browser.close();
}
