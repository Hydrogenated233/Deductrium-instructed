// Fresh workbench, including the real sheet, backup and question-draft paths.
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const root=new URL('../../guided/',import.meta.url);
const browser=await chromium.launch();
try {
    const page=await browser.newPage({viewport:{width:1300,height:850}});
    const errors=[];
    page.on('pageerror',e=>errors.push(e.message));
    page.on('dialog',d=>d.accept());
    await page.route('http://localhost/**',route=>{
        const {pathname}=new URL(route.request().url());
        if(pathname==='/')return route.fulfill({contentType:'text/html',body:'<iframe src="/workbench.html" width="1250" height="800"></iframe>'});
        const contentType=pathname.endsWith('.mjs')?'text/javascript':undefined;
        return route.fulfill({path:fileURLToPath(new URL('.'+pathname,root)),contentType});
    });
    await page.goto('http://localhost/');
    const frame=page.frameLocator('iframe'),input=frame.locator('#action-input');
    await frame.locator('#panel-1.show').waitFor();
    const rpc=(action,args={})=>page.evaluate(({action,args})=>new Promise((resolve,reject)=>{
        const requestId=crypto.randomUUID();
        function receive({data}){
            if(data?.requestId!==requestId)return;
            removeEventListener('message',receive);
            data.ok?resolve(data.value):reject(Error(data.error));
        }
        addEventListener('message',receive);
        frames[0].postMessage({source:'guided-book',action,requestId,...args},location.origin);
    }),{action,args});
    const backup=()=>rpc('snapshot'),restore=state=>rpc('restore',{state:JSON.parse(JSON.stringify(state))});
    const state=await backup();
    state.current.mode='creative';
    delete state.current.fs;
    await restore(state);
    await rpc('select',{id:'aa'});
    const run=async(...lines)=>{for(const line of lines){await input.fill(line);await input.press('Enter')}};
    const book=async()=>(await backup()).current.hsTable.classic;
    const sheet=async()=>{const b=await book();return b.sheets[b.index]};
    const formulas=async()=>(await sheet()).rows.map(row=>row[0]);
    const tab=i=>frame.getByRole('tab').nth(i).click();
    const add=()=>frame.getByRole('button',{name:'新建推理表'}).click();
    const reject=async line=>{
        const before=(await backup()).current;
        await run(line);
        const after=(await backup()).current;
        assert.equal(after.fs,before.fs,line);
        assert.deepEqual(after.favorites,before.favorites,line);
        const refs=s=>s.hsTable.classic.sheets.map(({rows,lastDeduction})=>[rows,lastDeduction]);
        assert.deepEqual(refs(after),refs(before),line);
        await input.press('Escape');
    };

    await run('d a1 A B d . C D');
    assert.deepEqual(await formulas(),['A>(B>A)','C>(D>C)']);
    for(const line of ['m Foo extra','clear d a1 A B d mp 0 0','pop bogus','d a1 C D extra',
        'hyp H $ bogus','meta c foo x x=x extra','m Foo d Foo bogus','clear m aBad'])await reject(line);
    // A rejected line must not detach the assertion system from its rule
    // table. The next declaration still determines the arity of applications.
    await run('meta f unary x y y=x');
    await reject('d a7 unary(x,z)');
    // Escape selects the rejected parameter for correction.
    await run('unary(x)');
    assert.equal((await formulas()).length,3);
    await run('pop');
    await run('m Foo d Foo');
    assert.equal((await sheet()).rows[0][1][0],'Foo');
    await add();
    await reject('rename Foo Bar bogus');
    await run('del Foo');
    assert.match(await frame.locator('#hint').innerText(),/推理表 1/);
    await tab(0);
    await run('clear');
    const oldDraft=await rpc('draft');
    await tab(1);
    await reject('del Foo bogus');
    await run('rename Foo Bar');
    assert.equal((await book()).sheets[0].lastDeduction,'Bar');
    await run('del Bar','d a1 A B m Bar');
    await restore(await backup());
    await tab(0);
    await run('d .');
    assert.deepEqual(await formulas(),[]);
    assert.match(await frame.locator('#hint').innerText(),/还没有上一条/);
    await run('d a1 F G m Foo');
    await rpc('resumeDraft',{draft:oldDraft});
    assert.equal((await sheet()).lastDeduction,null);

    await run('d a1 A');
    await input.fill('B → C');
    const expected='A>((B>C)>A)';
    const saved=await backup(),draft=await rpc('draft');
    for(const resume of [
        async()=>{await tab(1);await tab(0)},
        async()=>{await tab(1);await restore(await backup());await tab(0)},
        ()=>restore(saved),()=>rpc('resumeDraft',{draft}),
        ()=>frame.getByRole('button',{name:'复制表'}).click()
    ]){
        await resume();
        assert.equal(await input.inputValue(),'B → C');
        assert.match(await frame.locator('#autocomplete-list').innerText(),/A>\(\(B>C\)>A\)/);
        await input.press('Enter');
        assert.deepEqual(await formulas(),[expected]);
        await restore(saved);
    }
    await input.press('Enter');
    await frame.locator('#prop-list [ast-string="A"]').first().click();
    await tab(1);await tab(0);
    assert.equal(await input.inputValue(),'A');
    await restore(await backup());
    assert.equal(await input.inputValue(),'A');
    assert.deepEqual(await input.evaluate(el=>[el.selectionStart,el.selectionEnd]),[0,1]);
    assert.deepEqual(await formulas(),[expected]);
    const invalid=await backup(),tabs=invalid.current.hsTable.classic;
    tabs.sheets[tabs.index].pending=['clear'];
    await restore(invalid);
    assert.deepEqual(await formulas(),[expected]);

    // A selected rule is a reference, even before its last premise is submitted.
    await restore(state);
    await run('hyp $A $B $','d .& 0 1','m join','hyp A B $','d join 0');
    await input.fill('1');
    await add();
    await run('hyp H>A H>B $','d cjoin 0');
    await add();
    await run('meta cmt join');
    await input.fill('.&1');
    await add();
    await tab(1);
    await tab(3);
    await reject('rename join both bogus');
    assert.equal((await book()).sheets[0].pending[1],'join');
    await run('del join');
    assert.match(await frame.locator('#hint').innerText(),/推理表 1/);
    await run('rename join both','hyp $A $B $','d .& 1 0','m join');
    await restore(await backup());
    assert.deepEqual((await book()).sheets[2].pending,['meta','cmt','both']);
    await tab(1);
    assert.equal(await input.inputValue(),'d cboth 0');
    await run('d cboth 0 1');
    assert.equal((await formulas()).at(-1),'H>(A&B)');
    await tab(0);
    await input.press('Enter');
    await run('d join 0 1');
    assert.deepEqual(await formulas(),['A','B','A&B','B&A']);
    await run('inln 2','inln 3','rename both left');
    await add();
    await run('rename join right');
    await restore(await backup());
    assert.deepEqual((await book()).sheets[0].inline.map(([,row])=>row[1][0]),['left','right']);

    // A replacement can be saved before Enter, or pasted and executed immediately.
    await restore(state);
    const batch='d .i B\nd .i C';
    await run('d .i A','d mp 0 0');
    await input.fill(batch);
    await restore(await backup());
    assert.equal(await input.inputValue(),batch);
    await input.press('Enter');
    await run('d mp 0 0','d .i D\nd mp 0 0\nd .i F');
    assert.deepEqual(await formulas(),['A>A','B>B','C>C','D>D']);
    assert.equal(await input.inputValue(),'d mp 0 0\nd .i F');
    await input.press('Escape');
    await rpc('select',{id:'aa'});
    await run('d mp 0 0');
    await rpc('fillProofLine',{id:'aa',text:'d .i G'});
    await input.press('Enter');
    assert.equal((await formulas()).at(-1),'G>G');

    // New declarations are exclusive. Build a legacy overlap from independent
    // valid definitions to test both directions of the deletion check.
    await restore(state);
    await run('meta c oldkey x x=x','meta f oldfun x y y=x','meta c oldtag x x=x','meta prd oldpred x x=x');
    for(const line of ['meta f oldkey x y y=x','meta prd oldkey x x=x','meta c oldfun x x=x',
        'meta c oldpred x x=x','meta f oldpred x y y=x','meta prd oldfun x x=x'])await reject(line);
    const legacy=await backup();
    legacy.current.fs=legacy.current.fs.replaceAll('oldfun','oldkey').replaceAll('oldpred','oldtag');
    await restore(legacy);
    await run('d a7 oldkey(x)','d a7 oldtag','d a7 (Z,Q)','d a7 Z(Q(x))');
    assert.equal((await formulas()).length,4);
    await add();
    await run('del dcoldkey','del dvoldtag');
    const rules=JSON.parse((await backup()).current.fs)[4];
    assert.ok(!rules.dcoldkey && !rules.dvoldtag && rules.dfoldkey && rules.dcoldtag);
    await reject('del dfoldkey');
    await reject('del dcoldtag');
    await restore(await backup());
    await tab(0);
    await run('d .& 0 1');
    assert.equal((await formulas()).at(-1),'(oldkey(x)=oldkey(x))&(oldtag=oldtag)');
    assert.deepEqual(errors,[]);
    console.log('PASS: renamed prompts and inline calls, replacement batches, definition collisions and legacy dependencies');
    console.log('PASS: atomic command lines, cross-sheet repeat, prompts, copy, backup and draft restore');
} finally { await browser.close() }
