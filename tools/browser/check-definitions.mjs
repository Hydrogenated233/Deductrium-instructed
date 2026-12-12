import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE || 'playwright');
const browser = await chromium.launch();
try {
    const page = await browser.newPage(), errors = [];
    page.on('pageerror',error => errors.push(String(error)));
    await page.route('http://definitions.test/**',route => {
        const pathname = new URL(route.request().url()).pathname.slice(1);
        const types = {html:'text/html',js:'text/javascript',mjs:'text/javascript',css:'text/css',json:'application/json'};
        return route.fulfill({path:fileURLToPath(new URL(pathname==='tools/fixtures/hs2-notebook.html'?'../fixtures/hs2-notebook.html':'../../guided/'+pathname,import.meta.url)),contentType:types[pathname.split('.').at(-1)]+';charset=utf-8'});
    });
    async function start({fs,notebook,creative=true} = {}) {
        await page.goto('http://definitions.test/tools/fixtures/hs2-notebook.html');
        await page.evaluate(async ({fs,notebook,creative}) => {
            const {openLegacyWorkspace} = await import('./engine/legacy-workspace.js');
            const {SavesParser} = await import('./engine/fs/savesparser.js');
            window.classic = openLegacyWorkspace(creative);
            if (fs) new SavesParser(creative).deserialize(classic,fs);
            window.book = await openProofTable({creative,classic,notebook});
            window.snapshot = () => ({fs:new SavesParser(creative).serialize(classic),notebook:book.save()});
        },{fs,notebook,creative});
    }
    const button = page.locator('#define-symbol'), dialog = page.locator('#definition-dialog');
    const form = dialog.locator('form');
    async function create(kind,symbol,params,variable,body,valid=true) {
        await button.click();
        await form.locator('[name=kind]').selectOption(kind);
        await form.locator('[name=symbol]').fill(symbol);
        if (kind !== 'c') await form.locator('[name=params]').fill(params);
        if (kind !== 'prd') await form.locator('[name=variable]').fill(variable);
        await form.locator('[name=body]').fill(body);
        await form.getByRole('button',{name:'创建定义'}).click();
        if (valid) assert(!await dialog.isVisible(),symbol+' '+await form.locator('[role=status]').textContent());
        else {
            assert(await dialog.isVisible());
            assert(await form.locator('[role=status]').textContent());
            await dialog.getByRole('button',{name:'关闭'}).click();
        }
    }
    await start();
    await create('c','空元','','x','x=x');
    await create('c','small','','x','x=x',false);
    await create('c','_other','','x','x=y',false);
    await create('c','空元','','x','x=x',false);
    await create('f','pick','x','y','y=x');
    await create('f','hidden','x','y','y=z',false);
    await create('f','capture','x','y','∀x:y=x',false);
    await create('prd','same','x,y','','x=y');
    await create('prd','twice','x','','same(x,空元)');
    await create('prd','self','x','','self(x)',false);
    await create('prd','arity','x,x','','x=x',false);
    await create('prd','usez','x','','x=z',false);
    async function enter(command) {
        await page.locator('#hs-cmd-input textarea').fill(command);
        await page.locator('#cmd-ok-btn').click();
        assert(!await page.locator('#cmd-error').isVisible(),await page.locator('#cmd-error').textContent());
    }
    const rows = () => page.evaluate(() => book.rows().map(p => p.ast.toString()));
    await enter('dc空元'); await enter('dfpick'); await enter('dvtwice');
    const expected = await rows();
    assert.equal(expected[0],'∃x:x=x→空元=空元');
    assert.equal(expected[1],'∀x:∃y:y=x→∀x:pick(x)=x');
    assert.equal(expected[2],'∀x:(twice(x)↔same(x,空元))');
    await enter('m savedDefinition'); await enter('savedDefinition');
    const recorded = await rows();
    const save = await page.evaluate(() => snapshot());
    await start(save);
    assert.deepEqual(await rows(),recorded);
    await enter('savedDefinition');
    assert.equal((await rows()).at(-1),expected.at(-1));
    await start({fs:save.fs});
    await enter('dvtwice');
    assert.deepEqual(await rows(),[expected[2]]);
    const changed = JSON.parse(save.fs);
    changed[4]['dc空元'][0] = changed[4].dvsame[0];
    await start({fs:JSON.stringify(changed)});
    await button.click();
    assert.match(await dialog.locator('.definition-skipped').innerText(),/dc空元/);
    assert.match(await dialog.locator('.definition-skipped').innerText(),/dvtwice/);
    await start({creative:false});
    assert(!await button.isVisible());
    await page.evaluate(() => book.syncTools(['mf']));
    await button.click();
    assert.deepEqual(await form.locator('[name=kind] option').allTextContents(),['函数']);
    assert.deepEqual(errors,[]);
    console.log('已验证三种定义的解锁、变量约束、依赖与宏，以及两种存档的回读。');
} finally { await browser.close(); }
