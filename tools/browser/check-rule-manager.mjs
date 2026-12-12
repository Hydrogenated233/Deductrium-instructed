import assert from 'node:assert/strict';
import {LegacyCodec} from '../../guided/engine/legacy-codec.js';

// Called from the end-to-end browser suite with the user's real save and a
// three-rule beginner save. Test only through the public rule shelf.
export async function checkRuleManager(page,backup,large,importText,exportText,roundTrip){
  const frame=page.frameLocator('#engine'),list=frame.locator('#deduct-list');
  const row=name=>list.locator('[data-name='+JSON.stringify(name)+']');
  const assertSelected=async n=>{
    await page.waitForFunction(n=>document.querySelector('#engine').contentDocument?.getElementById('selection-count')?.textContent==='已选 '+n+' 项',n,{timeout:7000});
  };
  const codec=new LegacyCodec('survival');
  const orderFrom=code=>JSON.parse(codec.deserializeStr(code).split('-(=)-')[2]).at(-2);
  function rootEntries(order){
    const entries=[];
    for(let i=0;i<order.length;i++){
      const raw=order[i];
      if(raw.startsWith('< f >')){
        const [name,size]=raw.slice(5).split('::');entries.push(name);i+=Number(size);
      }else entries.push(raw);
    }
    return entries;
  }
  async function scrollToEnd(){
    await list.evaluate(el=>{
      for(let node=el;node;node=node.parentElement){
        if(node.scrollHeight>node.clientHeight+4&&/auto|scroll/.test(getComputedStyle(node).overflowY)){
          node.scrollTop=node.scrollHeight;return;
        }
      }
    });
  }
  const rootEntriesBefore=rootEntries(JSON.parse(large.engine.current.fs).at(-2));
  await frame.locator('#rule-search').fill('s35');
  const formula=row('s35').locator('.rule-formula');
  assert.notEqual(await formula.textContent(),'s35','??????????????');
  await formula.hover();
  assert(await formula.locator('span').count()>0,'???????????????');
  await frame.locator('#rule-search').fill('');
  await frame.locator('#organize').click();
  assert.equal(await frame.getByRole('button',{name:'下一页',exact:true}).count(),0);
  await row(rootEntriesBefore[0]).click();
  const rootCount=parseInt(await frame.locator('#pages').innerText(),10);
  assert(rootCount>=rootEntriesBefore.length);
  assert(await list.locator('.rule-row').count()<100,'长档只渲染视口里的规则');
  await page.keyboard.press('Control+a');await assertSelected(rootCount);
  await row(rootEntriesBefore[0]).click();
  await scrollToEnd();
  await list.locator('[data-index="'+(rootCount-1)+'"]').click({modifiers:['Shift']});
  await assertSelected(rootCount);
  const longFolder='长档整理';
  page.once('dialog',dialog=>dialog.accept(longFolder));
  await frame.locator('#bulk-actions').click();
  await frame.locator('#new-folder').click();
  await frame.locator('#rule-path button').first().click();
  await row('mp').click();await row('a1').click({modifiers:['Control']});
  await page.keyboard.press('Control+x');
  await frame.locator('#rule-search').fill(longFolder);
  await row(longFolder).dblclick();await page.keyboard.press('Control+v');
  await row('mp').waitFor();await row('a1').waitFor();
  const updated=await exportText(false);
  const topology=orderFrom(updated);
  assert(topology.some(x=>x.startsWith('< f >'+longFolder+'::2::')));
  const upstream=await roundTrip(updated);
  assert.deepEqual(orderFrom(upstream),topology,'原版应保留长档整理后的目录和逐项顺序');

  await importText(JSON.stringify(backup));
  await frame.locator('#organize').click();
  const folderName='测试 · 常用推理';
  page.once('dialog',dialog=>dialog.accept(folderName));
  await frame.locator('#bulk-actions').click();
  await frame.locator('#new-folder').click();
  const top=frame.locator('#rule-path').getByRole('button',{name:'规则库',exact:true});
  if(!await row('mp').isVisible())await top.click();
  const group=row(folderName);
  await row('mp').click();
  await row('a2').click({modifiers:['Control']});
  await assertSelected(2);
  await row('a2').click({modifiers:['Control']});
  await assertSelected(1);
  await row('a1').click({modifiers:['Control']});
  await row('a1').dragTo(group);
  await group.dblclick();
  await row('mp').waitFor();await row('a1').waitFor();
  assert.equal(await row('a2').count(),0);
  await row('mp').click();await page.keyboard.press('Control+a');await assertSelected(2);
  await row('mp').dragTo(top);
  await top.click();
  await row('mp').waitFor();await row('a1').waitFor();
  const exported=orderFrom(await exportText(false));
  assert(exported.some(x=>x.startsWith('< f >'+folderName+'::0::')),'拖出文件夹应更新原版目录计数');
  const names=exported.filter(x=>!x.startsWith('< f >'));
  assert.deepEqual([...names].sort(),JSON.parse(backup.engine.current.fs).at(-2).slice().sort(),'多选移动应保留全部规则');
  assert(names.indexOf('mp')<names.indexOf('a1'),'移动应保留所选项的相对顺序');
  const raw=await exportText(false);await importText(raw);
  assert.deepEqual(orderFrom(await exportText(false)),exported,'目录及顺序应能用原版格式往返');
  console.log('浏览器通过：真实长档连续滚动、跨屏范围、全选、多选拖入与移出、原生目录导出与回读。');
}
