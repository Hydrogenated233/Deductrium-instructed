import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readdir,readFile} from 'node:fs/promises';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';

const root = new URL('../../guided/',import.meta.url);
// Compiled modules from wxyhly/deductrium-2.0@93e9e666. Normalize checkout line endings.
const vendor = new URL('engine/v2/',root);
const hsFiles = (await readdir(new URL('hs/',vendor),{recursive:true}))
    .filter(f=>f.endsWith('.js')).map(f=>'hs/'+f.replaceAll('\\','/'));
const digest = createHash('sha256');
for (const file of [...hsFiles,'astrender.js','asttype.js','lang.js','listmgr.js'].sort()) {
    digest.update(file+'\n').update((await readFile(new URL(file,vendor),'utf8')).replaceAll('\r\n','\n'));
}
assert.equal(digest.digest('hex'),'cab2136706cd97859c3cff90da92e81e9b98f24026d93cd40ed363034df1ca35','上游 2.0 的推理模块已变更');
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE || 'playwright');
const browser = await chromium.launch();
try {
    const page = await browser.newPage();
    await page.route('http://hs.test/**', async route => {
        const path = new URL(route.request().url()).pathname.slice(1);
        const type = {js:'text/javascript', mjs:'text/javascript', html:'text/html', json:'application/json', css:'text/css'}[path.split('.').at(-1)];
        if (!type || path.includes('..')) return route.fulfill({status:404,body:''});
        await route.fulfill({path:fileURLToPath(new URL(path==='tools/fixtures/hs2-notebook.html'?'../tools/fixtures/hs2-notebook.html':path,root)), contentType:type+';charset=utf-8'});
    });
    await page.goto('http://hs.test/tools/fixtures/hs2-notebook.html');
    const errors = [];
    page.on('pageerror',e => errors.push(String(e)));
    const start = async (creative,zone='',notebook) => {
        await page.reload();
        await page.evaluate(async ({creative,zone,notebook}) => {
            window.book = await window.openProofTable({creative,zone,notebook,tools:[], onchange(){}});
        },{creative,zone,notebook});
    };
    const input = page.locator('#hs-cmd-input textarea');
    const problem = page.locator('#cmd-error');
    async function enter(command, succeeds=true) {
        await input.fill(command);
        await page.locator('#cmd-ok-btn').click({timeout:3500});
        const error = await problem.isVisible() ? await problem.innerText() : '';
        if (succeeds) assert.equal(error,'',command+' → '+error);
        else {
            assert(error,command+' should be rejected');
            await page.locator('#cmd-esc-btn').click();
        }
    }
    const rows = () => page.evaluate(() => window.book.rows().map(p=>p.ast.toString()));
    const check = line => page.evaluate(line => window.book.check(line),line);
    await start(false);
    await enter('a3 A B',false);
    assert.deepEqual(await rows(),[]);
    assert.equal(await check(341),false);

    // A fresh proof, independent of any player's notebook. UI operations may
    // change presentation, never the premises, inferred formulae or verdict.
    await start(false);
    for(const cmd of ['a1 A A','a1 A (A→A)','a2 A (A→A) A','mp 3 2','mp 4 1'])await enter(cmd);
    const baseline=await rows();
    const commands=()=>page.evaluate(()=>book.captureDraft().cmds);
    const proofCommands=await commands();
    async function checkIdentity(){
        assert.deepEqual(await rows(),baseline);
        assert.equal(await commands(),proofCommands);
        assert.equal(await check(37),true);
        assert.equal(await check(38),false);
    }
    await checkIdentity();
    const tab=page.locator('.sheet-tab').first();
    await tab.locator('.sheet-tab-name').dblclick();
    await tab.locator('input').fill('恒等律');
    await tab.locator('input').press('Enter');
    await page.locator('#propRows').hover();
    await checkIdentity();
    await tab.dragTo(page.locator('.sheet-tab-add'));
    assert.equal(await page.locator('.sheet-tab').count(),2);
    await checkIdentity();
    const duplicated=await page.evaluate(()=>book.save());
    await start(false,'',duplicated);
    await checkIdentity();
    // An ill-matched pair of lines remains ill-matched after reloading.
    await enter('mp 1 1',false);
    await checkIdentity();

    await start(true);
    await enter('hyp #nf($1,y)');
    await enter('a6 (∀x:$1) y');
    assert.equal(await check(341),false);
    await enter('m scopeRule');
    assert.equal(await check(341),true);
    assert.equal(await check(390),false);
    await enter('clear');
    await enter('a6 (y=y) y',false);
    assert.deepEqual(await rows(),[]);
    await enter('cond A');
    await enter('.i A');
    assert.equal(await check(51),true);
    assert.equal(await check(38),false);
    await enter('pop');
    await enter('clear');
    await enter('var x');
    await enter('d*1 x');
    assert.equal(await check(718),true);
    assert.equal(await check(719),false);
    await enter('pop');
    await enter('clear');
    await enter('mcnt (∀x:∀y:x=y) {y,x}');
    assert.equal((await rows()).at(-1),'∀x:∀y:x=y↔∀y:∀x:y=x');
    await enter('clear');
    await enter('hyp a=b');
    await enter('msbt> 1 (a=a) {2}');
    assert.equal((await rows()).at(-1),'a=a↔a=b');
    await enter('clear');
    await enter('.40*30',false);
    assert.deepEqual(await rows(),[]);
    await enter('d1200');
    assert.equal((await rows()).length,1);
    await enter('dR/1');
    await enter('dR/2');
    const [reciprocal, negative] = (await rows()).slice(-2);
    assert.match(reciprocal,/z≤0q∨∃m:/);
    assert.match(reciprocal,/m∈ℚ＼x∧¬m≤0q∧z≤1q\/m∧¬z=1q\/m/);
    assert.match(negative,/¬y=0r→/);
    for(const [room,command] of [['asep','asepx A'],['apn5','apn5x (y=y) y']]){
        await start(false,room);
        await enter(command);
        const result=await rows();
        assert.equal(result.length,1);
        const notebook=await page.evaluate(()=>book.save());
        await start(false,room,notebook);
        assert.deepEqual(await rows(),result);
        await start(false);
        await enter(command,false);
        assert.deepEqual(await rows(),[]);
    }
    assert.deepEqual(errors,[]);
    console.log('分表工作台通过生存权限、变量条件录制、局部作用域、嵌套换名、定点改写、数值预算与实数倒数的验证。');
} finally {
    await browser.close();
}
