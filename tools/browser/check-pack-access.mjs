import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {readFile} from 'node:fs/promises';
import {theoremPacks} from '../../guided/course/pack-access.mjs';
import {sections,lessonFor} from '../../guided/content/logic/fs.mjs';
import {sections as types,lessonFor as lessonType} from '../../guided/content/types/tt.mjs';
import {buildLibrary} from '../../guided/course/library.mjs';
import {groupSpecs} from '../../guided/content/curriculum.mjs';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const root=new URL('../../guided/',import.meta.url);
const catalog=JSON.parse(await readFile(new URL('data/catalog.json',root)));
const library=buildLibrary(catalog,[...sections,...types],lessonFor,lessonType);
const published=process.argv.includes('--published');
const base=published?'https://berylliumcopper.github.io/Deductrium-instructed/':'http://book.test/';
const browser=await chromium.launch();
try{
    const context=await browser.newContext({viewport:{width:1440,height:900}});
    if(!published)await context.route(base+'**',route=>{
        const file=new URL(route.request().url()).pathname.slice(1);
        const mime={mjs:'text/javascript',js:'text/javascript',html:'text/html',css:'text/css',json:'application/json',ttf:'font/ttf'}[file.split('.').at(-1)];
        if(!mime)return route.abort();
        return route.fulfill({path:fileURLToPath(new URL(file,root)),contentType:mime});
    });
    const errors=[];
    context.on('weberror',e=>errors.push(e.error().message));
    const seed=await context.newPage();
    await seed.goto(base+'index.html',{timeout:120000});
    const ready=page=>page.waitForFunction(()=>document.querySelector('#sync')?.textContent==='已保存到本机');
    await ready(seed);
    const empty=await seed.evaluate(async()=> (await import('./app/storage.mjs')).loadBook());
    await seed.close();
    // Give each case an isolated snapshot. No pre-existing user data is read.
    const editor=await context.newPage();
    await editor.goto(base+'guide.html',{waitUntil:'domcontentloaded',timeout:120000});
    const page=await context.newPage();
    page.setDefaultTimeout(15000);
    async function start(q,passed,amount){
        await page.goto('about:blank');
        const state=structuredClone(empty);
        Object.assign(state.book,{section:q.section,question:q.id,layer:'fs',opened:[q.section],preview:true});
        state.engine.current.global[1]=amount;
        if(passed)state.engine.current.global[0].push(q.id);
        await editor.evaluate(async state=>{
            const s=await import('./app/storage.mjs');
            await s.loadBook();await s.storeBook(state);
        },state);
        await page.goto(base+'index.html',{timeout:120000});
        await ready(page);
    }
    const close=id=>page.locator('#'+id+' .close').click();
    const card=page.locator('#pack-content .pack-card');
    for(const pack of theoremPacks){
        const q=[...library.byId.values()].find(q=>q.sourceLine===pack.line);
        const group=groupSpecs[q.section].find(g=>g.lines.includes(pack.line));
        const position=group.lines.indexOf(pack.line)+1;
        const offer=page.locator('#page .pack-offer[data-pack="'+pack.id+'"]');
        const open=()=>offer.locator('.pack-name').click();
        await editor.locator('#find').fill(pack.title,{timeout:120000});
        const entry=editor.locator('#index a[href="#q-'+pack.line+'"]');
        await entry.click({timeout:120000});
        await editor.locator('#solution h1').filter({hasText:q.title}).waitFor();
        assert((await editor.locator('.pack-note').innerText()).includes(pack.title));
        await start(q,false,5000);
        assert.equal(await offer.evaluate(el=>el.previousElementSibling.dataset.questionId),q.id);
        assert.equal(await offer.locator('.pack-source').innerText(),'解锁题 · 本组第 '+position+' 题「'+q.title+'」');
        assert.equal(await offer.locator('.pack-status').innerText(),pack.fee?'通过后可购买 · 5 mg':'通过后解锁');
        await open();
        assert((await card.locator('.route-link').first().innerText()).includes(q.title));
        assert(!(await card.innerText()).includes(pack.questionAlias));
        if(pack.fee)assert(await card.locator('button.primary').isDisabled());
        await close('pack-sheet');
        await page.locator('#open-index').click();
        await page.locator('#search').fill(pack.questionAlias);
        const found=page.locator('#index-results .question-row[data-question-id="'+q.id+'"]');
        assert.equal(await found.locator('.qname').innerText(),q.title);
        await page.locator('#search').fill(pack.rules[0]);
        assert.equal(await found.locator('.qname').innerText(),q.title);
        await close('library-dialog');
        await page.locator('#target').getByRole('button',{name:'定理与术语速查'}).click();
        await page.locator('#tool-search').fill(q.title);
        const reference=page.locator('#tool-results [data-card="'+pack.id+'"]');
        assert((await reference.locator('.pack-condition').textContent()).includes(q.title));
        await page.locator('#see-unlocks').click();
        await page.locator('#unlock-search').fill(pack.questionAlias);
        const route=page.locator('#unlock-routes summary').filter({hasText:pack.title}).first();
        assert((await route.innerText()).includes(q.title));
        await close('unlock-sheet');
        if(!pack.fee)continue;

        await start(q,true,4000);
        assert.match(await offer.innerText(),/还差 1 mg/);
        await open();
        assert(await card.locator('button.primary').isDisabled());
        await close('pack-sheet');
        await page.locator('.practice-head button').click();
        assert(await offer.isVisible());
        await offer.locator('.pack-source').click();
        await page.locator('#page .question-row.selected').waitFor();
        assert.equal(await page.locator('#page .question-row.selected .qname').innerText(),q.title);

        await start(q,true,5000);
        assert.equal(await offer.locator('.pack-status').innerText(),'可购买 · 5 mg');
        assert.equal(await page.locator('#target .pack-name').filter({hasText:pack.title}).count(),1);
        await page.setViewportSize({width:380,height:760});
        if(!await offer.isVisible())await page.locator('#mobile-pane').click();
        assert(await offer.evaluate(el=>el.clientWidth>0&&el.scrollWidth<=el.clientWidth+1));
        await page.setViewportSize({width:1440,height:900});
        await open();
        assert.match(await page.locator('#wallet').textContent(),/5 mg/);
        await card.getByRole('button',{name:'支付 5 mg 开通'}).click();
        await page.locator('#pack-content .earned-pack').waitFor();
        assert.equal(await card.locator('button.primary').count(),0);
        await close('pack-sheet');
        await ready(page);
        assert.equal(await offer.locator('.pack-status').innerText(),'已取得');
        const state=await page.evaluate(async()=> (await import('./app/storage.mjs')).loadBook());
        const [entries,balance,spent]=state.engine.current.global;
        assert.equal(balance,0);assert.equal(spent,5000);
        assert.equal(entries.filter(x=>x===pack.id).length,1);
        await page.reload({timeout:120000});await ready(page);
        await open();
        assert.equal(await card.locator('button.primary').count(),0);
        await close('pack-sheet');
    }
    assert.deepEqual(errors,[]);
    console.log('四个包的书页位置、前置题题名和旧称搜索通过。两个付费包已核对未通过、差额、筛选、窄屏、实际支付及重载。');
}finally{await browser.close()}
