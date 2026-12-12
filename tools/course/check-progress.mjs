import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {chapters,buildLibrary} from '../../guided/course/library.mjs';
import {sections as fs,lessonFor as fsLesson} from '../../guided/content/logic/fs.mjs';
import {sections as tt,lessonFor as ttLesson} from '../../guided/content/types/tt.mjs';
import {achievementRows,unlistedAchievements} from '../../guided/course/achievements.mjs';

export async function checkProgress(page,save){
  const catalog=JSON.parse(await readFile(new URL('../../guided/data/catalog.json',import.meta.url),'utf8'));
  const library=buildLibrary(catalog,[...fs,...tt],fsLesson,ttLesson);
  const done=new Set([...save.book.passed,...save.book.historical]);
  const panel=page.locator('#progress');
  let exploreLink,expectedTargets;
  for(const {id} of chapters){
    const questions=library.byChapter.get(id).flatMap(s=>library.bySection.get(s.id));
    const remaining=questions.filter(q=>!done.has(q.id));
    const explorations=remaining.filter(q=>q.challenge);
    const row=panel.locator('[data-chapter="'+id+'"]');
    assert.equal(await row.locator('progress').getAttribute('max'),String(questions.length));
    assert.equal(await row.locator('progress').getAttribute('value'),String(questions.length-remaining.length));
    assert.equal(await row.locator('.pending-count').textContent(),'未通过 '+remaining.length);
    assert.equal(await row.locator('.explore-count').textContent(),'其中探索题 '+explorations.length);
    if(explorations.length&&!exploreLink){
      exploreLink=row.locator('button.explore-count');
      expectedTargets=explorations.map(q=>q.id);
    }
  }
  assert(exploreLink,'需要至少一个未完成的探索题来验证目录筛选');
  await exploreLink.click();
  const results=page.locator('#index-results');
  assert.equal(await results.locator('[data-kind="explore"]').getAttribute('aria-pressed'),'true');
  assert.deepEqual(await results.locator('.question-row').evaluateAll(rows=>rows.map(r=>r.dataset.questionId)),expectedTargets);
  await results.locator('[data-kind="regular"]').click();
  assert.equal(await results.locator('[data-badge="challenge"]').count(),0);
  await page.locator('#library-dialog .close').click();

  await panel.getByRole('button',{name:'成就',exact:true}).click();
  const wall=page.locator('#achievement-progress');
  const earned=new Set(save.engine.current.global[0].filter(id=>id.startsWith('[ach]')).map(id=>id.slice(5)));
  assert.equal(await wall.locator('.achievement-row').count(),achievementRows.length);
  const cells=await wall.locator('.achievement-row').evaluateAll(rows=>rows.map(row=>[...row.children].map(cell=>[cell.dataset.state,cell.lastChild.textContent])));
  achievementRows.forEach((names,i)=>{
    const reveal=i===0||names.some(name=>earned.has(name));
    assert.deepEqual(cells[i],names.map(name=>[earned.has(name)?'earned':reveal?'available':'hidden',reveal?name:'?']));
  });
  const earnedOnWall=achievementRows.flat().filter(name=>earned.has(name)).length;
  assert.equal(await wall.locator('h3').textContent(),'成就墙 · 已获得 '+earnedOnWall+' / '+achievementRows.flat().length);
  for(const extra of unlistedAchievements.filter(name=>earned.has(name)))assert((await wall.textContent()).includes(extra));
  await panel.getByRole('button',{name:'章节进度',exact:true}).click();
}
