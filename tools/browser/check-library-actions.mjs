import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {createServer} from 'node:http';
import {createRequire} from 'node:module';
import {tollFor} from '../../guided/course/economy.mjs';

const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE || 'playwright');
const root = new URL('../../guided/', import.meta.url);
const mime = {'.html':'text/html', '.js':'text/javascript', '.mjs':'text/javascript', '.css':'text/css', '.json':'application/json'};
const server = createServer(async (req, res) => {
    try {
        const {pathname} = new URL(req.url, 'http://localhost');
        res.setHeader('Content-Type', mime[pathname.match(/\.[^.]+$/)?.[0]] || 'text/html');
        if (pathname === '/') {
            res.end('<!doctype html><meta charset=utf-8><iframe src="/workbench.html" width="1280" height="820"></iframe>');
            return;
        }
        res.end(await readFile(new URL('.'+pathname, root)));
    } catch {
        res.writeHead(404).end();
    }
});
await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
let browser;
try {
    browser = await chromium.launch();
    const page = await browser.newPage({viewport:{width:1320,height:860}});
    let confirmDeletion = true;
    page.on('dialog', dialog => {
        if (dialog.type() === 'prompt') return dialog.accept('规则删除测试夹');
        return confirmDeletion ? dialog.accept() : dialog.dismiss();
    });
    await page.goto('http://127.0.0.1:'+server.address().port);
    const frame = page.frameLocator('iframe');
    await frame.locator('#panel-1.show').waitFor();
    const rpc = (action, params = {}) => page.evaluate(({action, params}) => new Promise((resolve, reject) => {
        const requestId = crypto.randomUUID();
        function receive({data}) {
            if (data?.requestId !== requestId) return;
            window.removeEventListener('message', receive);
            if (data.ok) resolve(data.value);
            else reject(Error(data.error));
        }
        window.addEventListener('message', receive);
        document.querySelector('iframe').contentWindow.postMessage({source:'guided-book', requestId, action, ...params}, location.origin);
    }), {action, params});
    const run = async (...commands) => {
        for (const command of commands) {
            await frame.locator('#action-input').fill(command);
            await frame.locator('#classic-execute').click();
        }
    };
    const identity = variable => [
        'd a1 '+variable+' '+variable+'>'+variable,
        'd a1 '+variable+' '+variable,
        'd a2 '+variable+' '+variable+'>'+variable+' '+variable,
        'd mp 2 0', 'd mp 3 1'
    ];
    const snapshot = async () => (await rpc('snapshot')).current;
    const storedRules = current => JSON.parse(current.fs)[5];
    const status = () => frame.locator('#rule-status').innerText();
    const pick = name => frame.getByRole('checkbox', {name:'选择 '+name, exact:true}).check();
    const more = () => frame.locator('#bulk-actions').click();
    const tabs = frame.locator('#classic-sheets [role=tab]');
    const catalog = JSON.parse(await readFile(new URL('data/catalog.json', root), 'utf8'));

    await rpc('select', {id:'aa'});
    // Reading a rule must not require a pointer to enter its formula first.
    const ruleFormula = key => frame.locator('.rule-row[data-key="'+key+'"] .rule-formula');
    for (const key of ['mp','a1','a2']) {
        const formula = ruleFormula(key);
        const before = await formula.innerText();
        const colored = await formula.evaluate(el => {
            const parameter = el.querySelector('.replvar');
            return parameter && getComputedStyle(parameter).color !== getComputedStyle(el).color;
        });
        await formula.hover();
        assert.equal(before, await formula.innerText(), key+' changed its notation on hover');
        assert.ok(colored, key+' needs colored parameters before hover');
    }
    await page.mouse.move(0,0);
    await frame.locator('#rule-search').fill('mp');
    assert.equal(await ruleFormula('mp').innerText(), '(($0→$1), $0 ⊢ $1)');
    await frame.locator('#rule-search').clear();
    console.log('PASS: full rule notation and colored parameters on first display and after filtering');

    await run(...identity('a'));
    assert.equal(await rpc('check', {id:'aa'}), true);
    await rpc('purchase', {gateId:tollFor(catalog.find(item => item.id === '.i')).id});
    await run('clear', ...identity('$0'), 'm EraseBase', 'clear', 'd EraseBase $0', 'm EraseLeaf', 'clear');
    assert.deepEqual(storedRules(await snapshot()).filter(name => name.startsWith('Erase')), ['EraseBase', 'EraseLeaf']);
    await run('d EraseLeaf a');
    await frame.getByRole('button', {name:'新建推理表', exact:true}).click();
    assert.equal(await tabs.count(), 2);

    await frame.locator('#organize').click();
    await frame.locator('#rule-search').fill('Erase');
    await pick('EraseBase');
    await pick('EraseLeaf');
    await more();
    await frame.locator('#favorite').click();
    confirmDeletion = false;
    const [confirmation] = await Promise.all([
        page.waitForEvent('dialog'), frame.locator('#deduct-list').press('Meta+Backspace')
    ]);
    assert.match(confirmation.message(), /2 条推理规则/);
    assert.deepEqual((await snapshot()).favorites.sort(), ['EraseBase', 'EraseLeaf']);
    confirmDeletion = true;
    await frame.locator('#delete-rules').click();
    assert.match(await status(), /p0.*EraseLeaf/);
    assert.deepEqual(storedRules(await snapshot()).filter(name => name.startsWith('Erase')), ['EraseBase', 'EraseLeaf']);

    await tabs.first().click();
    await run('clear', 'del EraseBase');
    assert.match(await frame.locator('#hint').innerText(), /EraseLeaf/);
    await run('entr EraseLeaf');
    assert.match(await frame.locator('#hint').innerText(), /EraseLeaf.*推理宏内/);
    await pick('EraseBase');
    await pick('EraseLeaf');
    await frame.locator('#delete-rules').click();
    assert.match(await status(), /退出正在查看的推理宏「EraseLeaf」/);
    await frame.locator('#classic-cancel').click();
    await pick('EraseBase');
    await pick('EraseLeaf');
    await frame.locator('#deduct-list').press('Delete');
    assert.match(await status(), /2 条所选规则/);
    assert.deepEqual((await snapshot()).favorites, []);

    await frame.locator('#rule-search').fill('');
    const movedRules = storedRules(await snapshot()).filter(name => ['a1','mp'].includes(name));
    await pick('a1');
    await pick('mp');
    await more();
    await frame.locator('#move').click();
    const folder = frame.getByRole('checkbox', {name:'选择 规则删除测试夹', exact:true});
    await folder.check();
    const before = storedRules(await snapshot());
    const folderIndex = before.findIndex(name => name.startsWith('< f >规则删除测试夹::'));
    assert.ok(folderIndex >= 0);
    assert.deepEqual(before.slice(folderIndex+1, folderIndex+3), movedRules);
    await frame.locator('#delete-rules').click();
    assert.match(await status(), /已解散 1 个文件夹/);
    const final = await snapshot();
    assert.deepEqual(storedRules(final), before.filter((_, index) => index !== folderIndex));
    assert.ok(storedRules(final).every(name => !name.startsWith('Erase')));
    const code = await rpc('export');
    await rpc('import', {code});
    const reloaded = await snapshot();
    assert.deepEqual(storedRules(reloaded), storedRules(final));
    assert.deepEqual(reloaded.favorites, []);
    assert.equal(reloaded.hsTable.classic.sheets.length, 2);

    const orphan = await rpc('snapshot');
    const fs = JSON.parse(orphan.current.fs);
    fs[5].push('EraseOrphan');
    orphan.current.fs = JSON.stringify(fs);
    await rpc('restore', {state:orphan});
    await run('del EraseOrphan');
    assert.match(await frame.locator('#hint').innerText(), /已移除 1 条所选规则/);
    assert.ok(!storedRules(await snapshot()).includes('EraseOrphan'));
    console.log('PASS: rule deletion confirmation and cancellation, native dependencies, inactive sheet, macro view, batch Delete, folder lift, favorites, export/import, orphan deletion');

    // Short formulas can share the line. Long ones must get the full row
    // below the name, both in the regular shelf and in the organizer.
    const long = 'd a1 ('+Array(16).fill('a>b').join('>')+') c';
    await run('clear', long, 'm s123', long, 'm set.extensionality');
    const example = await rpc('snapshot');
    example.current.favorites = ['s123'];
    await rpc('restore', {state:example});
    const search = frame.locator('#rule-search');
    for (const width of [1200,660]) {
        await page.locator('iframe').evaluate((el,w)=>el.width=w, width);
        for (const editing of [false,true]) {
            for (const key of ['a1','s123','set.extensionality']) {
                await search.fill(key);
                const layout = await frame.locator('.rule-row[data-key="'+key+'"]').evaluate(row=>{
                    const name = row.querySelector('.rule-name');
                    const range = document.createRange();
                    range.selectNodeContents(name);
                    const label = row.querySelector('.rule-identity').getBoundingClientRect();
                    const formula = row.querySelector('.rule-formula').getBoundingClientRect();
                    const end = row.getBoundingClientRect().right - parseFloat(getComputedStyle(row).paddingRight);
                    return {
                        oneLine: range.getBoundingClientRect().height <= parseFloat(getComputedStyle(name).lineHeight)+1,
                        beside: formula.left >= label.right && formula.top < label.bottom,
                        fullRow: formula.top >= label.bottom && Math.abs(formula.left-label.left)<1 && Math.abs(formula.right-end)<1,
                        fits: row.scrollWidth <= row.clientWidth+1
                    };
                });
                assert.deepEqual(layout, {oneLine:true,beside:key==='a1',fullRow:key!=='a1',fits:true}, key+' width='+width+' editing='+editing);
            }
            await frame.locator('#organize').click();
        }
    }
    console.log('PASS: rule names stay horizontal and long formulas use the full row below');
} finally {
    await browser?.close();
    server.close();
}
