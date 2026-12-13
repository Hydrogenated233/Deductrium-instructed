import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {createServer} from 'node:http';
import {createRequire} from 'node:module';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const root=fileURLToPath(new URL('../../guided/',import.meta.url));
const mime={'.html':'text/html','.mjs':'text/javascript','.js':'text/javascript','.css':'text/css','.json':'application/json'};
const server=createServer(async(req,res)=>{
  try{
    const file=path.resolve(root,'.'+decodeURIComponent(new URL(req.url,'http://localhost').pathname));
    if(!file.startsWith(root))throw Error();
    const content=await readFile(file);
    res.writeHead(200,{'Content-Type':(mime[path.extname(file)]||'text/plain')+';charset=utf-8'}).end(content);
  }catch{res.writeHead(404).end()}
});
await new Promise(r=>server.listen(0,'127.0.0.1',r));
let browser;
try{
  browser=await chromium.launch();
  const context=await browser.newContext({viewport:{width:1420,height:850}});
  const errors=[];
  const saved=page=>page.waitForFunction(()=>document.getElementById('sync').textContent==='已保存到本机'&&!document.body.hasAttribute('aria-busy'));
  const open=async()=>{
    const p=await context.newPage();
    p.on('pageerror',e=>errors.push(e.message));
    await p.goto('http://127.0.0.1:'+server.address().port+'/index.html');
    await saved(p);
    return p;
  };
  const input=p=>p.frameLocator('#engine').locator('#action-input');
  const write=async(p,text)=>{
    await input(p).fill(text);
    await p.waitForFunction(()=>document.getElementById('sync').textContent==='正在保存…');
    await saved(p);
  };
  const first=await open();
  await write(first,'a1 A B');
  await first.locator('#open-save').click();
  const [download]=await Promise.all([first.waitForEvent('download'),first.locator('#export-full').click()]);
  const backup=await readFile(await download.path(),'utf8');
  await first.locator('#save-dialog .close').click();
  const second=await open();
  await write(first,'a1 C D');
  await second.locator('#bookmark').click();
  await second.waitForFunction(()=>document.getElementById('sync').textContent!=='正在保存…');
  const third=await open();
  assert.equal(await input(third).inputValue(),'a1 C D','旧页面覆盖了新进度');
  assert.match(await second.locator('#sync').innerText(),/保存失败|冲突/);
  await second.close();
  await first.close();
  for(const text of ['a1 E F','d a1 X Y']){
    await input(third).fill(text);
    await third.reload();await saved(third);
    assert.equal(await input(third).inputValue(),text,'刷新丢失末次输入');
  }
  await third.locator('#open-save').click();
  await third.locator('#save-dialog summary').click();
  const paste=async value=>{
    await third.locator('#import-text').fill(value);
    await third.locator('#import-paste').click();
    await third.locator('#import-preview button').waitFor();
  };
  await paste(backup);
  await third.locator('#import-text').fill('已修改');
  assert(!await third.locator('#import-preview button').isVisible());
  const damaged=JSON.parse(backup);
  damaged.engine.current.tt='invalid';
  await paste(JSON.stringify(damaged));
  await third.locator('#import-preview button').click();
  await third.locator('#save-result').filter({hasText:'未载入'}).waitFor();
  assert.equal(await input(third).inputValue(),'d a1 X Y');
  await paste(backup);
  await third.locator('#import-preview button').click();
  await third.locator('#save-dialog').waitFor({state:'hidden'});
  await saved(third);
  assert.equal(await input(third).inputValue(),'a1 A B');
  await third.reload();await saved(third);
  assert.equal(await input(third).inputValue(),'a1 A B');
  const run=async text=>{await input(third).fill(text);await input(third).press('Enter')};
  for(const line of ['d a1 a a>a','d a1 a a','d a2 a a>a a','d mp 2 0','d mp 3 1'])await run(line);
  await third.locator('#target .primary').click();
  await third.locator('#target .feedback').filter({hasText:'证明已验证'}).waitFor();
  const jump=async(line,target)=>{
    await third.evaluate(line=>location.hash='q-'+line,line);
    await third.waitForFunction(t=>document.querySelector('#target .formula')?.textContent.trim()===t,target);
    await saved(third);
  };
  await write(third,'d a1 m');
  await jump(803,'U');
  await third.locator('[data-layer=fs]').click();
  await run('d a1 w k');await write(third,'d a2 w');
  await jump(37,'a>a');
  assert.equal(await input(third).inputValue(),'d a1 m');
  await third.locator('#target').getByText('分步提示',{exact:true}).click();
  await third.locator('#hint-pane').getByText('恢复本题推演',{exact:true}).click();
  await saved(third);
  await third.locator('#hint-sheet .close').click();
  await third.locator('#page [data-question-id="2,2,4,4"]').click();
  await third.locator('[data-layer=tt]').click();await saved(third);
  await third.reload();await saved(third);
  assert.equal(await third.locator('#target .formula').textContent(),'b>b');
  assert.equal(await third.locator('[data-layer=tt]').getAttribute('aria-pressed'),'true');
  const sheets=await third.evaluate(async()=>{
    const {loadBook}=await import('/app/storage.mjs');
    return (await loadBook()).engine.current.hsTable.classic.sheets;
  });
  assert(sheets.some(s=>s.input==='d a2 w'&&s.rows.some(([value])=>value==='w>(k>w)')));
  const hints=()=>third.locator('#target').getByText('分步提示',{exact:true}).click();
  await hints();
  await third.locator('#hint-pane textarea').fill('读到这里');
  await third.locator('#open-index').click();
  await third.locator('#library-dialog .close').click();
  await saved(third);await third.reload();await saved(third);
  assert(!await third.locator('#hint-sheet').isVisible());
  await hints();
  assert.equal(await third.locator('#hint-pane textarea').inputValue(),'读到这里');
  await third.locator('[data-layer=progress]').click();await saved(third);
  await third.reload();await saved(third);
  await third.locator('[data-layer=fs]').click();await saved(third);
  await third.reload();await saved(third);
  assert(!await third.locator('#hint-sheet').isVisible());
  await third.locator('#open-index').click();
  await third.locator('#search').fill('恒等推理宏');
  await third.locator('#index-results [data-question-id=".i"]').click();
  const action=third.locator('#target .primary');
  await action.filter({hasText:'支付'}).waitFor();
  await saved(third);await third.reload();await saved(third);
  assert.match(await action.textContent(),/支付 1/);
  await action.click();await action.filter({hasText:'验证证明'}).waitFor();
  await saved(third);await third.reload();await saved(third);
  assert.equal(await action.textContent(),'验证证明');
  assert.match(await third.locator('#wallet').textContent(),/：0 µg/);
  assert.deepEqual(errors,[]);
  console.log('多页面、即时刷新、导入回滚、跨层草稿、攻略跳转、侧栏和收费题恢复通过');
}finally{await browser?.close();server.close()}
