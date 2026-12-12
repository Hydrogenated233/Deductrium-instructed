// Compare the two shipped browser runtimes with identical unlocked rules.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';

const root=new URL('../../',import.meta.url);
const read=path=>readFile(new URL(path,root),'utf8');
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const bases=['original/deductrium-20261212/deductrium-main/js','guided/engine'];
for(const file of ['astparser','initial','core','assist','savesparser']){
  const [original,guided]=await Promise.all(bases.map(async base=>{
    const source=await read(base+'/tt/'+file+'.js');
    return source.replaceAll('\r\n','\n').replace(/\/\/# sourceMappingURL=[^\n]+\s*$/,'').trimEnd();
  }));
  // The guided runtime may skip occupied names within a single cache load.
  // Any other change still fails the source comparison.
  const expected=file==='core'?original.replace(
    '        const mapInv = new Map();\n        for (const inf of newInfered) {',
    '        const mapInv = new Map();\n'+
    '        // Each insertion takes the first free number. No name is removed during\n'+
    '        // this loop, so all numbers below the one just returned remain occupied.\n'+
    '        let nextName = 0;\n        for (const inf of newInfered) {'
  ).replace(
    '            const ninf = this.state.inferTable.addNewName(0, ctxt);',
    '            const ninf = this.state.inferTable.addNewName(nextName, ctxt);\n'+
    '            nextName = Number(ninf) + 1;'
  ):original;
  assert.equal(guided,expected,'类型论运行时代码已改变：'+file);
}
const catalog=JSON.parse(await read('guided/data/catalog.json'));
const targets=catalog.filter(q=>q.kind==='t').map(q=>q.target);
const proofs=JSON.parse(await read('guided/data/tt-proofs.json'));
const fixtures=Object.entries(proofs).map(([line,proof])=>{
  const q=catalog.find(item=>item.sourceLine===Number(line));
  return {line:q.sourceLine,proof,target:q.target,definition:q.kind==='t:='?q.name.slice(2):null};
});
// Use the real GUI for theorem and definition checks without launching the surrounding game.
const html=(await read('guided/workbench.html')).replace('<script type="module" src="engine/bridge.js"></script>','');
const browser=await chromium.launch();
async function run(base){
  const page=await browser.newPage();
  try{
    await page.route('http://tt-parity.test/**',async route=>{
      const path=new URL(route.request().url()).pathname;
      if(path==='/')return route.fulfill({body:html,contentType:'text/html;charset=utf-8'});
      if(!path.startsWith('/'+base+'/')||!path.endsWith('.js'))return route.fulfill({status:404,body:''});
      return route.fulfill({path:fileURLToPath(new URL('.'+path,root)),contentType:'text/javascript;charset=utf-8'});
    });
    await page.goto('http://tt-parity.test/');
    return await page.evaluate(async({base,fixtures,targets})=>{
      const directory='/'+base+'/';
      const {TTGui}=await import(directory+'tt/gui.js');
      const {ASTParser}=await import(directory+'tt/astparser.js');
      const {Assist}=await import(directory+'tt/assist.js');
      const {Core,InferTable}=await import(directory+'tt/core.js');
      const nativeLang=await import(directory+'lang.js');
      if(nativeLang.langMgr)nativeLang.langMgr.lang='zh';
      const parser=new ASTParser(), gui=new TTGui(true,true);
      // Install the entire native rule set and run the real survival puzzle checks.
      gui.updateTypeList(gui.unlockedTypes);
      gui.puzzleDefs=new Set(fixtures.map(f=>f.definition).filter(Boolean));
      // Three original definition puzzles sample random inputs. Supply the same
      // sequence in both isolated pages, without changing either runtime module.
      let seed=19;
      Math.random=()=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)/2**32);
      function reset(){
        document.activeElement.blur();
        for(const input of gui.getInhabitatArray())input.parentElement.remove();
        gui.userDefinedConsts=[];
        gui.getHottDefCtxt(0);
      }
      function enter(source){
        gui.updateInhabitList();
        const input=gui.getInhabitatArray().at(-1);
        input.value=source;
        if(document.activeElement===input)input.blur();
        else input.onblur({});
        const classes=input.parentElement.classList;
        return !classes.contains('error')&&!classes.contains('infering');
      }
      function exercise(f){
        reset();
        if(f.line===1044)enter(fixtures.find(item=>item.line===1042).proof);
        const source=f.definition?f.proof:'('+f.proof+') : ('+f.target+')';
        const ast=parser.parse(source);
        const parsed=parser.stringify(ast);
        const type=gui.core.checkType(ast,[],true);
        const row=enter(source);
        const gate=f.definition?gui.queryDefPuzzle(f.definition):gui.queryType(f.target);
        if(!row||!gate)throw Error('示范未通过 '+f.line);
        return {line:f.line,parsed,elaborated:parser.stringify(ast),type:parser.stringify(type),gate};
      }
      const examples=fixtures.map(exercise);
      function rejected(source,target,definition=false){
        reset();
        const row=enter(source),gate=definition?gui.queryDefPuzzle(target):gui.queryType(target);
        if(row||gate)throw Error('无效证明被接受 '+source);
        return [source,row,gate];
      }
      const negatives=[rejected('0b : nat','nat'),rejected('rfl : (0=1)','0=1'),
        rejected('_ : False','False'),rejected('Fin := Ln:nat.True','Fin',true)];
      reset();
      // Record each intermediate tactic goal plus the final proof term.
      const assistant=new Assist(gui.core,'Pa:U,a->a');
      const goals=()=>assistant.goal.map(g=>parser.stringify(g.type));
      const steps=[goals()];
      for(const command of [['intro','A'],['intro','x'],['exact','x'],['qed']]){
        assistant[command[0]](...command.slice(1));
        steps.push(goals());
      }
      const term=parser.stringify(assistant.elem);
      if(!enter('('+term+') : (Pa:U,a->a)')||!gui.queryType('Pa:U,a->a'))throw Error('策略证明项未通过内核');
      const reductions=['(Lx:nat.x) 3','add 2 3','mul 3 4'].map(source=>{
        const ast=parser.parse(source);
        return parser.stringify(assistant.whnf(ast,[]));
      });
      reset();
      const checkRow=(source,accept)=>{
        if(enter(source)!==accept)throw Error(base+' 行判定不符 '+source);
      };
      for(const source of ['True : U','U : U1','U1 : U2','(Lx:U.x) True : U',
        '(Lf:(nat->nat).Lx:nat.f x) === (Lf:(nat->nat).f)',
        '@refl _ nat 0 : 0=0','tw := Lx:nat.succ (succ x)','tw 0 === 2','rfl : tw 0=2'])checkRow(source,true);
      for(const source of ['True : U1','U : U','U1 : U','(Lx:U.x) U : U',
        '(Lf:(nat->nat).Lx:nat.f (succ x)) === (Lf:(nat->nat).f)',
        '(Lp:(nat X nat).(pr0 p,pr1 p)) === (Lp:(nat X nat).p)',
        'tw 0 === 3','rfl : tw 0=3','ghost === ghost','0 nat === 0 nat'])checkRow(source,false);
      reset();
      enter('rflx := refl ?x');
      if(gui.queryType('3=3'))throw Error('含待定参数的模板直接通过了题目');
      checkRow('rflx : 3=3',true);
      checkRow('rflx : 0b=0b',true);
      checkRow('rflx : 0=1',false);
      if(!gui.queryType('3=3')||!gui.queryType('0b=0b')||gui.queryType('0=1'))throw Error('模板实例判定不符');
      reset();
      for(const row of ['missing := ?p : False','borrow := missing','borrow : False'])enter(row);
      if(gui.queryType('False'))throw Error('未填的证明空位被当成了 False 的证明');
      reset();
      checkRow('ib := 0b',true);checkRow('ib : Bool',true);
      const first=gui.getInhabitatArray()[0];
      first.value='ib := true';first.onblur({updateDefs:true});
      if(gui.queryType('Bool'))throw Error('修改前提后仍然沿用了失效的类型标注');
      reset();
      // Reuse one cache in a table with gaps, with outer and cached contexts.
      const cacheCore=new Core();
      cacheCore.clearState();
      const table=cacheCore.state.inferTable;
      for(const name of ['0','2','10','named'])table.list.set(name,[]);
      const cachedAst=parser.parse('Pa:?alpha,?beta');
      const cachedTable=new InferTable(cachedAst);
      cachedTable.list.get('beta').push(['a',parser.parse('?alpha'),1]);
      cachedTable.rel['?beta:']=parser.parse('?alpha');
      const cachedBonds=cacheCore.state.bondVarRel.clone();
      const context=[['outer',parser.parse('nat'),100]];
      const cacheLoads=[];
      for(let i=0;i<3;i++){
        if(i===2)table.list.delete('0');
        const ast=cacheCore.loadConstTypeCache(context,cachedAst,cachedTable,cachedBonds,2);
        cacheLoads.push(structuredClone({ast,list:[...table.list],rel:table.rel}));
      }
      gui.disableAxiom('ua','ua_id2eqv','id2eqv_ua','fnext','fnext_happly','happly_fnext');
      gui.updateTypeList(gui.unlockedTypes);
      for(const name of ['ua','@ua','fnext','@fnext','ua_id2eqv','fnext_happly'])checkRow(name,false);
      checkRow('0I : I',true);
      gui.enableAxiom('ua','ua_id2eqv','id2eqv_ua');
      gui.disableAxiom('I','0I','1I','ind_I','rec_I','segI','apd_segI','ap_segI');
      gui.updateTypeList(gui.unlockedTypes);
      checkRow('@ua',true);checkRow('0I : I',false);checkRow('segI',false);checkRow('@fnext',false);
      reset();
      const beginner=new TTGui(false,true);
      beginner.updateTypeList(beginner.unlockedTypes);
      for(const source of ['7','7 === 7','succ','0 : nat','refl true : true=true']){
        beginner.updateInhabitList();
        const row=beginner.getInhabitatArray().at(-1);
        row.value=source;
        if(document.activeElement===row)row.blur();else row.onblur({});
        if(!row.parentElement.matches('.error,.infering'))throw Error('提前使用未解锁规则 '+source);
      }
      // The GUI and background replay share the same calculation cases.
      // Compare those cases verbatim after normalizing indentation and receiver.
      const checker=base.startsWith('guided/')?(await import(directory+'tt/notebook-judge.js')).checkDefinitionPuzzle:gui.queryDefPuzzle;
      const puzzleBody=checker.toString().replaceAll('this.core','core').split('const def = core.state.userDefs[name];')[1];
      if(!puzzleBody)throw Error('未找到定义题的计算检查');
      return {parsedTargets:targets.map(t=>parser.stringify(parser.parse(t))),
        puzzleChecker:puzzleBody.split(/\r?\n/).map(line=>line.trim()).join('\n'),
        examples,negatives,steps,term,reductions,cacheLoads};
    },{base,fixtures,targets});
  }finally{await page.close()}
}
try{
  const original=await run(bases[0]);
  const guided=await run(bases[1]);
  assert.deepEqual(guided,original);
  assert.deepEqual(original.reductions,['3','5','12']);
  assert.deepEqual(original.cacheLoads.map(({ast})=>ast.nodes.map(node=>node.name)),
    [['?1','?3'],['?4','?5'],['?0','?6']]);
  console.log('类型层双轨核对通过：'+targets.length+' 个类型目标的解析、'+fixtures.length+' 份证明（含全部 '+fixtures.filter(f=>f.definition).length+
    ' 道定义题）、4 个拒绝样例、3 个归约、一条逐步策略证明和 3 次定义缓存加载。');
}finally{await browser.close()}
