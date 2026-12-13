import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const root=new URL('../../guided/',import.meta.url);
const browser=await chromium.launch();
try{
    const page=await browser.newPage({viewport:{width:1350,height:860},colorScheme:'light'});
    await page.addInitScript(()=>{
        Object.defineProperty(navigator,'clipboard',{value:{writeText:async text=>{window.copiedProof=text;}}});
    });
    await page.context().route('http://guide.test/**',async route=>{
        const file=new URL(route.request().url()).pathname.slice(1)||'index.html';
        const mime={mjs:'text/javascript',js:'text/javascript',html:'text/html',css:'text/css',json:'application/json',ttf:'font/ttf'}[file.split('.').at(-1)];
        if(!mime)return route.abort();
        return route.fulfill({path:fileURLToPath(new URL(file,root)),contentType:mime});
    });
    await page.goto('http://guide.test/index.html');
    await page.waitForFunction(()=>document.querySelector('#sync')?.textContent==='已保存到本机');
    assert.match(await page.locator('#guide-link').getAttribute('href'),/guide.html#q-37$/);
    const workbench=page.frameLocator('#engine'),input=workbench.locator('#action-input');
    await input.fill('d a1 a a>a');await input.press('Enter');
    const line=workbench.locator('#prop-list').getByText('a',{exact:true}).first();
    await line.waitFor();
    const opening=page.waitForEvent('popup');
    await page.locator('#guide-link').click();
    const bookGuide=await opening;
    await bookGuide.locator('#solution h1').waitFor();
    await bookGuide.locator('.return').click();
    await page.waitForURL('**/index.html#q-37');
    assert.match(bookGuide.url(),/guide.html#q-37$/);
    assert.equal(page.context().pages().length,2);
    assert(await line.count(),'从攻略回到教材要保留已写的推导');
    await bookGuide.close();
    await page.locator('#open-save').click();
    await page.getByLabel('显示主题').selectOption('dark');
    await page.locator('#save-dialog .close').click();
    for(const frame of page.frames())await frame.waitForFunction(()=>document.documentElement.dataset.theme==='dark');
    await page.goto('http://guide.test/guide.html#q-420');
    await page.locator('#solution h1').waitFor();
    assert.match(await page.locator('#solution').innerText(),/\$1/);
    assert.equal(await page.locator('.return').getAttribute('href'),'index.html#q-420');
    assert.equal(await page.locator('#index a').count(),594);
    const graph=await page.evaluate(async()=>{
        const {loadGuide}=await import('/solutions/catalog.mjs');
        const g=await loadGuide(),missing=[];
        for(const line of g.order){
            const record=g.records[line];
            for(const {line:from,name} of record.imports||[]){
                if(g.positions.get(from)>g.positions.get(line))missing.push([line,from,'order']);
                const origin=g.records[from];
                const parts=origin.sections||[origin,...origin.alsoProved||[]].flatMap(s=>s.partialSections||[]);
                const found=parts.some(p=>p.commands.some(cmd=>cmd==='m '+name||cmd.split(/\s*:=/,1)[0]===name&&cmd.includes(':=')));
                if(!found)missing.push([line,from,name]);
            }
        }
        let longest;
        for(const line of g.order){
            const sections=g.records[line].sections||[];
            for(const [part,section] of sections.entries()){
                if(section.commands.length>(longest?.commands.length||0))longest={line,part,commands:section.commands,groups:section.groups};
            }
        }
        return {missing,order:g.order,numbered:g.route.steps.length,longest};
    });
    assert.deepEqual(graph.missing,[],'每个引理名都应指向先前可见的定义');
    assert.deepEqual(await page.locator('#index a').evaluateAll(links=>links.map(a=>Number(a.hash.slice(3)))),graph.order);
    assert.deepEqual(await page.locator('#index .step-number').allTextContents(),
        Array.from({length:graph.numbered},(_,i)=>String(i+1)));
    await page.locator('#find').fill('Fin');
    assert((await page.locator('#index a').count())>0);
    assert((await page.locator('#index a').count())<594);
    await page.locator('#find').fill('book775L43');
    assert(await page.locator('#index a[href="#q-780"]').count(),'可以按攻略里的引理名找回使用它的证明');
    await page.goto('http://guide.test/guide.html#q-37');
    await page.locator('.proof-part').first().waitFor();
    assert.match(await page.locator('.proof-part').first().innerText(),/d mp 3 1/);
    assert.equal(await page.locator('#solution > .target').textContent(),'a>a');
    const longest=graph.longest;
    assert(longest.commands.length>50);
    await page.goto('http://guide.test/guide.html#q-'+longest.line);
    const tables=page.locator('.proof-tables');
    await tables.waitFor();
    assert.equal(await tables.locator('[data-command]').count(),0);
    await tables.locator(':scope > summary').click();
    const longPart=tables.locator('.proof-part').nth(longest.part);
    await longPart.locator(':scope > summary').click();
    const longPage=longPart.locator('.command-page').last();
    await longPage.waitFor();
    assert.equal(await longPart.locator('[data-command]').count(),0);
    await longPart.getByRole('button',{name:/复制本表命令|复制本段代码/}).click();
    assert.equal(await page.evaluate(()=>window.copiedProof),longest.commands.join('\n'));
    await longPage.locator('summary').click();
    const lastCommand=longPage.locator('[data-command="'+(longest.commands.length-1)+'"] .step-code');
    assert.equal(await lastCommand.textContent(),longest.commands.at(-1));
    assert(await longPart.locator('[data-command]').count()<=50);
    await longPage.locator('summary').click();
    await lastCommand.waitFor({state:'detached'});
    const milestone=longest.groups?.at(-1);
    if(milestone&&await page.locator('.proof-conclusion').getByRole('button',{name:milestone.title,exact:true}).count()){
        await page.locator('.proof-conclusion').getByRole('button',{name:milestone.title,exact:true}).click();
        const row=longPart.locator('[data-command="'+milestone.start+'"]');
        await row.waitFor();
        assert(await row.evaluate(el=>document.activeElement===el));
    }
    await page.goto('http://guide.test/guide.html#q-777');
    const sevenPlan=page.locator('.proof-conclusion');
    await sevenPlan.getByRole('button',{name:'用素数的定义收尾'}).waitFor();
    assert((await sevenPlan.innerText()).includes('a×b=7'));
    assert.equal(await page.locator('.proof-part li[data-command]').count(),0);
    await sevenPlan.getByRole('button',{name:'用素数的定义收尾'}).click();
    await page.locator('.proof-part').last().locator('li[data-command="0"]').waitFor();
    await page.goto('http://guide.test/guide.html#q-780');
    const sources=page.locator('.notebook .name-links a');
    assert.deepEqual((await sources.allTextContents()).sort(),['book775L43','book779L2','bookInput779']);
    assert.equal(await page.locator('.proof-part').count(),2,'调用前两题，只需两张新表');
    await page.locator('.notebook .name-links').getByRole('link',{name:'bookInput779',exact:true}).click();
    const recorded=page.locator('.cited-definition .step-code');
    await recorded.waitFor();
    assert.equal(await recorded.textContent(),'m bookInput779');
    assert.equal(await page.locator('.return').getAttribute('href'),'index.html#q-779');
    await page.locator('.navlinks a').last().click();
    await page.waitForURL('**/guide.html#q-780');
    await page.locator('.notebook .name-links').first().waitFor();
    const primeReading=page.locator('#solution .reading').filter({hasText:'最小因子'});
    await primeReading.first().locator('summary').click();
    assert.match(await primeReading.first().innerText(),/素因子|Prime/);
    const collapsed=page.locator('.proof-tables:not([open]) > summary');
    if(await collapsed.count())await collapsed.first().click();
    const firstUse=page.locator('button').filter({hasText:/看这条引理怎样用于第/}).first();
    const sourcePart=firstUse.locator('xpath=ancestor::details[contains(@class,"proof-part")]');
    if(!await sourcePart.evaluate(part=>part.open))await sourcePart.locator(':scope > summary').click();
    const [,sheet,row]=/第 (\d+) 表的 p(\d+)/.exec(await firstUse.innerText());
    await firstUse.click();
    const destination=page.locator('.proof-part').nth(Number(sheet)-1).locator('li[data-command="'+row+'"]');
    await destination.waitFor();
    assert(await destination.evaluate(el=>document.activeElement===el),'引理链接应当定位到实际调用的命令');
    await page.goto('http://guide.test/guide.html#q-1570');
    const fin=page.locator('.notebook .name-links').getByRole('link',{name:'Fin',exact:true});
    await fin.click();
    assert.match(await page.locator('.cited-definition .step-code').textContent(),/^Fin\s*:=/);
    await page.goto('http://guide.test/guide.html#q-1350');
    await page.locator('.return[href="index.html#q-1350"]').waitFor();
    assert.doesNotMatch(await page.locator('#solution .location').textContent(),/附录/);
    await page.goto('http://guide.test/guide.html#q-1562');
    await page.getByText('探索题的条件').waitFor();
    assert.match(await page.locator('#solution').innerText(),/布尔翻转/);
    for(const viewport of [{width:1350,height:860},{width:900,height:380},{width:960,height:300},{width:360,height:740}]){
        await page.setViewportSize(viewport);
        await page.goto('http://guide.test/guide.html#q-37');
        await page.waitForFunction(()=>document.querySelector('.return')?.getAttribute('href')==='index.html#q-37');
        const index=page.locator('#index');
        const lastGroup=index.locator('details').last();
        if(!await lastGroup.evaluate(group=>group.open))await lastGroup.locator('summary').click();
        await page.waitForFunction(()=>document.querySelector('#index > details:last-child')?.open);
        await index.scrollIntoViewIfNeeded();
        const lastEntry=lastGroup.locator('a').last();
        const destination=await lastEntry.getAttribute('href');
        await index.evaluate(node=>{node.scrollTop=node.scrollHeight;});
        const bounds=await lastEntry.evaluate(entry=>{
            const item=entry.getBoundingClientRect();
            const nav=entry.closest('nav');
            const list=nav.getBoundingClientRect();
            return {top:item.top,bottom:item.bottom,listTop:list.top,listBottom:list.bottom,height:innerHeight};
        });
        assert(bounds.top>=Math.max(0,bounds.listTop)-1 && bounds.bottom<=Math.min(bounds.height,bounds.listBottom)+1,
            `目录末项未完整显示（${viewport.width}×${viewport.height}） ${JSON.stringify(bounds)}`);
        await lastEntry.click();
        assert.equal(new URL(page.url()).hash,destination);
        await page.waitForFunction(hash=>document.querySelector('.return')?.getAttribute('href')==='index.html'+hash,destination);
        await page.locator('#solution .navlinks').waitFor();
        const details=page.locator('#solution details');
        await details.evaluateAll(items=>items.forEach(item=>{item.open=true;}));
        await page.evaluate(()=>window.scrollTo(0,document.documentElement.scrollHeight));
        assert(await page.locator('#solution .navlinks').evaluate(footer=>{
            const {top,bottom}=footer.getBoundingClientRect();
            return top>=0 && bottom<=innerHeight+1;
        }),
            `攻略正文底部未完整显示（${viewport.width}×${viewport.height}）`);
        assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    }
    await page.getByLabel('显示主题').selectOption('auto');
    await page.emulateMedia({colorScheme:'dark'});
    await page.waitForFunction(()=>document.documentElement.dataset.theme==='dark');
    await page.emulateMedia({colorScheme:'light'});
    await page.waitForFunction(()=>document.documentElement.dataset.theme==='light');
    await page.evaluate(async()=>{
        const {loadBook,storeBook}=await import('/app/storage.mjs');
        const saved=await loadBook();
        saved.book.opened.push('tt-nat');
        await storeBook(saved);
    });
    for(const viewport of [{width:1350,height:860},{width:390,height:740}]){
        await page.setViewportSize(viewport);
        await page.goto(`http://guide.test/index.html?viewport=${viewport.width}#q-1031`);
        const statement='请定义一个常量 what，使得下面的定义相等成立\nwhat 0b === what 1b True';
        const target=page.locator('#target .formula').filter({hasText:'what 0b === what 1b True'});
        await target.waitFor();
        assert.equal(await target.textContent(),statement);
        assert(await target.evaluate(formula=>{
            const line=new Range();
            const text=formula.firstChild;
            line.setStart(text,text.length-'what 0b === what 1b True'.length);
            line.setEnd(text,text.length);
            return line.getBoundingClientRect().bottom<=formula.getBoundingClientRect().bottom+1;
        }),`定义 what 的等式被裁切（${viewport.width}×${viewport.height}）`);
        await page.getByRole('button',{name:'读完整题面'}).click();
        const full=page.locator('#full-statement pre');
        await full.waitFor();
        assert.equal(await full.textContent(),statement);
        await page.locator('#statement-sheet').getByRole('button',{name:'分步提示',exact:true}).click();
        assert.equal(await page.locator('#hint-pane pre.example').first().textContent(),statement);
        await page.locator('#hint-sheet .close').click();
        await page.goto('http://guide.test/guide.html#q-1031');
        const guideStatement=page.locator('#solution > .target');
        await guideStatement.waitFor();
        assert.equal(await guideStatement.textContent(),statement);
    }
    await page.goto('http://guide.test/guide.html#q-2790');
    await page.locator('#solution h1').filter({hasText:'有限小数'}).waitFor();
    assert.match(await page.locator('#solution').innerText(),/千分之三百七十五|0\.375/);
    assert.doesNotMatch(await page.locator('#solution').innerText(),/尚缺完整证明/);
    await page.goto('http://guide.test/guide.html#q-2836');
    await page.locator('#solution h1').filter({hasText:'非负分割的乘积'}).waitFor();
    assert.match(await page.locator('#solution').innerText(),/非负|0q<=m/);
    assert.doesNotMatch(await page.locator('#solution').innerText(),/2 是最大元|原式要求恰好写成积/);
    await page.goto('http://guide.test/guide.html#q-2855');
    await page.locator('.return[href="index.html#q-2855"]').waitFor();
    const reading=await page.locator('#solution').innerText();
    const [download]=await Promise.all([
        page.waitForEvent('download'),
        page.getByRole('button',{name:'下载本题分表命令'}).click()
    ]);
    assert.equal(download.suggestedFilename(),'Deductrium-2855.txt');
    const stream=await download.createReadStream();
    const chunks=[];
    for await(const chunk of stream)chunks.push(chunk);
    const plain=Buffer.concat(chunks).toString('utf8');
    assert.match(reading,/完整证明/);
    assert.match(plain,/把第 v 项放进同一个区间/);
    assert.match(plain,/先在笔记中保留以下规则/);
    assert.match(plain,/表 1　/);
    assert.match(plain,/m bLimReverse/);
    const numberUse=page.locator('#solution .notebook a[href*="/def/"]').first();
    const ref=await numberUse.getAttribute('href');
    await numberUse.click();
    assert.equal(new URL(page.url()).hash,ref);
    await page.locator('#solution .cited-definition').waitFor();
    assert.equal(await page.locator('#solution .cited-definition pre').textContent(),'m '+decodeURIComponent(ref.split('/def/')[1]));
    console.log('594 项攻略目录、末项与末题正文滚动、教材题目链接、搜索、逐行证明、探索题、移动布局、完整题面和跨工作台主题均通过。');
}finally{await browser.close();}
