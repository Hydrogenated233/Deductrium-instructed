// node repro.mjs path/to/js
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const path = process.argv[2] ||
  'original/deductrium-20261212/deductrium-main/js';
const root = pathToFileURL(resolve(path) + '/');
const load = name => import(new URL(name, root));
globalThis.window = {};
const lang = await load('./lang.js');
if (lang.langMgr) lang.langMgr.lang = 'zh';
const {initFormalSystem} = await load('./fs/initial.js');
const {ASTParser} = await load('./fs/astparser.js');
const parser = new ASTParser();
const p = text => parser.parse(text);
const fresh = () => {
  const {fs} = initFormalSystem(true);
  fs.fastmetarules = 'cvuqe><:#zZQR';
  return fs;
};
const apply = (fs, name, args = [], refs = []) => fs.deduct({
  deductionIdx: name, conditionIdxs: refs,
  replaceValues: args.map(p)
});
function attempt(fn) {
  try { fn(); return 'ok'; }
  catch (e) { return 'error'; }
}
const out = (id, ...values) => console.log(id, ...values);
const constant = fs =>
  fs.metaNewConstant(['koi','x','x=x'].map(p), 'test*');
const pred = (fs, name) =>
  fs.metaNewVerb([p(name), p('x=x'), [p('x')]], 'test*');

// @case 01
{
  const a = fresh();
  constant(a);
  const test = () => a.addHypothese(p('Vkoi:koi=koi'));
  const first = attempt(test);
  const b = fresh();
  out('01', first, attempt(test));
}

// @case 02
{
  const f = fresh();
  pred(f, 'wet');
  pred(f, 'fin');
  for (const arg of ['g(x)', 'fin(x)', 'Vx:x=x']) {
    const expr = 'wet(' + arg + ')';
    out('02', arg, attempt(() => apply(f,'a1',[expr,'B'])));
  }
  out('02', 'a7', attempt(() => apply(f,'a7',['Vx:x=x'])));
}

// @case 03
{
  const f = fresh();
  apply(f, 'a4', ['$z','$z=$z','$z']);
  apply(f, 'va7', ['$z','$z']);
  apply(f, 'mp', [], [0,1]);
  f.addMacro('self','test*');
  f.removePropositions();
  apply(f, 'self', ['koi']);
  out('03', attempt(() => constant(f)),
      attempt(() => f.expandMacroWithProp(0)));
}

// @case 04
{
  for (const name of ['.4+3','vv.2*1','.1*1']) {
    const f = fresh();
    apply(f, name, name.startsWith('vv') ? ['x','y'] : []);
    const before = parser.stringifyTight(f.propositions[0].value);
    apply(f, '.i', ['B']);
    const inline = attempt(() => f.inlineMacroInProp(0));
    const rows = f.propositions;
    const last = rows.at(-1)?.value;
    out('04', name, inline, rows.length, before,
        parser.stringifyTight(rows.at(-2).value),
        last ? parser.stringifyTight(last) : 'empty');
  }
}

// @case 05
{
  const f = fresh();
  for (const name of ['dQ0.00','dR3']) {
    const status = attempt(() => name.startsWith('dQ')
      ? f.generateQLiteralDef(name)
      : f.generateRLiteralDef(name));
    const ast = f.deductions[name]?.conclusion;
    out('05', name, status, ast && parser.stringifyTight(ast));
  }
}

// @case 06
const {Core} = await load('./tt/core.js');
const tt = await load('./tt/astparser.js');
const {initTypeSystem} = await load('./tt/initial.js');
const tp = new tt.ASTParser();
const parse = text => tp.parse(text);
function makeCore() {
  const c = new Core();
  const rules = initTypeSystem();
  for (const n of ['nat','0','succ','Bool','0b','@pair']) {
    const {ast} = rules.find(({ast:a}) =>
      a.type === ':' && a.nodes[0].name === n);
    c.state.sysTypes[n] = c.desugar(Core.clone(ast.nodes[1]),true);
  }
  const pair = parse('@pair _ _ _');
  c.registConstType('pair',pair);
  c.state.sysDefs.pair = c.desugar(pair,true);
  return c;
}
{
  const c = makeCore();
  const u = parse('U(@max _ _) : U(@max _ _)');
  c.checkType(Core.clone(u),[],false);
  c.registConstType('u',u);
  c.state.userDefs.u = c.desugar(u.nodes[0],true);
  const read = () => c.checkType(parse('(1,u)'),[],false);
  out('06',attempt(read),attempt(read));
}

// @case 07
{
  for (const type of ['Bool X nat','nat X Bool']) {
    const c = makeCore();
    const term = () => parse('(1,0b) : ' + type);
    const check = attempt(() => c.checkType(term(),[],false));
    const save = attempt(() => c.registConstType('z',term()));
    out('07',type,check,save,Object.hasOwn(c.state.defTypes,'z'));
  }
}

// @case 08
{
  const f = fresh();
  f.metaNewConstant(['foo','x','x=x'].map(p),'test*');
  f.metaNewConstant(['bar','x','x=foo'].map(p),'test*');
  out('08',attempt(() => f.removeDeduction('dcfoo')),
      f.consts.has('foo'),!!f.deductions.dcbar);
}

// @case 09
{
  for (const suffix of ['True', 'True : False']) {
    const s = 'a := true : ' + suffix;
    out('09',s,attempt(() => parse(s)));
  }
}

// @workbench
// node repro.mjs path/to/js --workbench
const inputs = [
  ["13a","fs","meta f foo x y (y=x)&(Ex:~(y=x))","d dffoo"],
  ["13b","fs","meta f foo x y (y=x)&(Et:~(y=t))","d dffoo"],
  ["14a","fs","d a4 x {x|x@x}=x y","d a6 {x|x@x}=z x"],
  ["14b","fs","d a4 x {t|t@x}=x y","d a6 {t|t@x}=z x"],
  ["14c","fs","d d{|@} w x x x"],
  ["14d","fs","d dsqrt q","d dsqrt t"],
  ["14e","fs","d vdsqrt q q","d <a4 0 4r","d <a4 0 0r"],
  ["14f","fs","d vdsqrt t t","d <a4 0 4r","d <a4 0 0r"],
  ["15a","fs","d d()pr x y xU(x,y)"],
  ["15b","fs","d d()pr u v xU(x,y)"],
  ["15c","fs","hyp Ex:Ey:(xU(x,y))=(x,y) $","d <d()pr 0"],
  ["15d","fs","d d()pr x y xU(x,z)","d d()pr x y yU(z,y)"],
  ["16a","fs","hyp #crp((x=z)&(Vy:x=y),x,y) $"],
  ["16b","fs","hyp #crp((Vy:x=y)&(x=z),x,y) $"],
  ["16c","fs","hyp #crp((x=z)&(Vw:x=w),x,y) $"],
  ["16d","fs","d a4 x (x=z)&(Vy:x=y) y"],
  ["17a","fs","d .i A)","d a7 x:y","d .i A,B","d .i A>B)>&C"],
  ["17b","fs","hyp A,B $","hyp A>C $","d mp 1 0"],
  ["17c","fs","hyp B $","hyp A>C $","d mp 1 0"],
  ["18a","fs","d .i (x,y)","d .i {x}","d a7 Vx:x=x","d a7 A>B"],
  ["18b","fs","meta f foo x y y=x","d a7 foo(x)","d a7 foo(x,z)","d a7 S(x,y)"],
  ["18c","fs","meta prd foo x x=x","hyp foo(x,z) $","d .i Prime(x,y)"],
  ["19a","False","a:=(Lx:U.x) _","v:=true:a"],
  ["19b","False","a:=(Lx:U.x) _","v:=true:a","v:False"],
  ["19c","False","a:=(Lx:U.x) True","v:=true:a","v:False"],
  ["19d","False","true:False"],
  ["20a","False","q:=0","f:=Ly:nat.refl q : Pq:nat,q=0","f 1:1=0","trans (ind_nat (Lx:nat.U) False (Lx:nat.Ly:U.True)) (f 1) true : False"],
  ["20b","1=0","q:=0","f:=Ly:nat.refl q : Pz:nat,z=0","f 1:1=0"],
  ["20c","tt","q:=0","Ly:nat.q === Lq:nat.q","Lq:nat.q === Ly:nat.q"],
  ["21a","False","bad:=Lsucc:nat->nat.refl 1 : Psucc:nat->nat,1=succ 0","bad (Lx:nat.0):1=0","trans (ind_nat (Lx:nat.U) False (Lx:nat.Ly:U.True)) (bad (Lx:nat.0)) true : False"],
  ["21b","1=0","bad:=Lf:nat->nat.refl 1 : Pf:nat->nat,1=f 0","bad (Lx:nat.0):1=0"],
  ["22a","tt","u:=U","u===U","La:u.Lx:a.x","La:U.Lx:a.x"],
  ["22b","tt","u:=U","a:=nat:u","a->a","La:(Lx:U1.x) U.Lx:a.x"],
  ["23a",":=Fin","Fin:=ind_nat (Lx:nat.U) False (Lx:nat.Ly:U._)","Fin 1 === False","Fin 1 === False+True"],
  ["23b",":=Fin","Fin:=ind_nat (Lx:nat.U) False (Lx:nat.Ly:U.y+True)","Fin 1 === False","Fin 1 === False+True"],
  ["23c",":=Fin","Fin:=Lx:nat.False"],
  ["24a",":=del_0","del_0:=ind_List (Ll:List nat.List nat) nil (Lx:nat.Lxs:List nat.Lr:List nat.ind_nat (Ln:nat.List nat) xs (Ln:nat.Lz:List nat.cons x r) x)","del_0 (cons 0 (cons 0 nil)) === nil","del_0 (cons 0 (cons 0 nil)) === cons 0 nil"],
  ["24b",":=del_0","del_0:=ind_List (Ll:List nat.List nat) nil (Lx:nat.Lxs:List nat.Lr:List nat.ind_nat (Ln:nat.List nat) r (Ln:nat.Lz:List nat.cons x r) x)","del_0 (cons 0 (cons 0 nil)) === nil","del_0 (cons 0 (cons 0 nil)) === cons 0 nil"],
  ["24c",":=del_0","del_0:=Ll:List nat.l"],
  ["25a","tt","id := Lx:_,x","id true : True","id 0 : nat","(id true,id 0) : True X nat","(id 1,id 0) : nat X nat","((Lx:_,x) true,(Lx:_,x) 0) : True X nat","id id true : True","(Lx:_,x) (Lx:_,x) true : True"],
  ["25b","tt","r := refl _","r : eq 1 1","r : eq 0 0","(r,r) : (eq 1 1) X (eq 0 0)","(r,r) : (eq 1 1) X (eq 1 1)","(refl _,refl _) : (eq 1 1) X (eq 0 0)","(rfl,rfl) : (eq 1 1) X (eq 0 0)","r : eq 1 0","rfl : eq 1 0"],
  ["25c","tt","same := Lx:?a,Ly:?a,x","same 0 true : nat","same 0 1 : nat","(same true true,same 0 1) : True X nat"],
  ["26a",":=lenList","lenList := La:U,ind_List (Ll:List a,nat) 0 (Lx:a,Ll:List a,Ln:nat,succ n)","lenList : Pa:U,Pl:List a,nat","lenList False nil === 0","lenList U (cons nat (cons True nil)) === 2","cons nat (cons True nil) : List U","U : U1","U : U","lenList U","lenList Bool (cons 1b (cons 0b nil)) === 2"],
  ["26b",":=lenList","lenList := La:U,Ll:List a,0"],
  ["26c",":=lenList","lenList := La:U_,ind_List (Ll:List a,nat) 0 (Lx:a,Ll:List a,Ln:nat,succ n)","lenList U (cons nat (cons True nil)) === 2","lenList Bool (cons 1b (cons 0b nil)) === 2"],
  ["27a",":=sumList","hd := ind_List (Ll:List nat,nat) 0 (Lx:nat,Ll:List nat,Ln:nat,x)","tl := ind_List (Ll:List nat,List nat) nil (Lx:nat,Ll:List nat,Lr:List nat,l)","sumList := Ll:List nat,add (hd l) (add (hd (tl l)) (hd (tl (tl l))))","sumList (cons 1 (cons 2 (cons 3 nil))) === 6","sumList (cons 1 (cons 2 (cons 3 (cons 4 nil)))) === 10","sumList (cons 1 (cons 2 (cons 3 (cons 4 nil)))) === 6"],
  ["27b",":=sumList","sumList := ind_List (Ll:List nat,nat) 0 (Lx:nat,Ll:List nat,Ln:nat,add x n)","sumList (cons 1 (cons 2 (cons 3 (cons 4 nil)))) === 10","sumList (cons 1 (cons 2 (cons 3 (cons 4 nil)))) === 6"],
  ["27c",":=sumList","sumList := Ll:List nat,0"]
];

if (process.argv.includes('--workbench')) {
  const {readFile} = await import('node:fs/promises');
  const {createRequire} = await import('node:module');
  const {fileURLToPath} = await import('node:url');
  const {chromium} = createRequire(import.meta.url)(
    process.env.PLAYWRIGHT_PACKAGE || 'playwright');
  // Load the original DOM and GUI modules without starting the map or loading saves.
  const html = (await readFile(new URL('../index.html', root),'utf8'))
    .replace(/<script type="module" src="js\/game.js">\s*<\/script>/,'');
  const browser = await chromium.launch();
  try {
    const page = await browser.newPage();
    await page.route('**/*', route => {
      const url = new URL(route.request().url());
      if (url.origin !== 'http://repro.test') return route.abort();
      if (url.pathname === '/') return route.fulfill({
        body:html,contentType:'text/html;charset=utf-8'});
      if (url.pathname === '/gui.css') return route.fulfill({
        path:fileURLToPath(new URL('../gui.css',root)),contentType:'text/css'});
      if (!/^\/js\/[\w/.-]+\.js$/.test(url.pathname)) return route.abort();
      const file = new URL(url.pathname.slice(4), root);
      if (!file.href.startsWith(root.href)) return route.abort();
      return route.fulfill({path:fileURLToPath(file),contentType:'text/javascript;charset=utf-8'});
    });
    for (const [id,goal,...lines] of inputs) {
      await page.goto('http://repro.test/');
      const result = await page.evaluate(async ({id,goal,lines}) => {
        (await import('/js/lang.js')).langMgr.lang = 'zh';
        const el = id => document.getElementById(id);
        el('panel').classList.remove('hide');
        el('panel-0').classList.remove('show');
        el(goal === 'fs' ? 'panel-1' : 'panel-2').classList.add('show');
        const enter = (input,line) => {
          input.focus();
          if (document.activeElement !== input) throw Error('Input not focused');
          input.value = line;
          input.dispatchEvent(new Event('input',{bubbles:true}));
          input.dispatchEvent(new KeyboardEvent('keydown',{key:'Enter',bubbles:true}));
        };
        const rows = [];
        if (goal === 'fs') {
          const {FSGui} = await import('/js/fs/gui.js');
          const gui = new FSGui(el('prop-list'),el('deduct-list'),el('meta-list'),
            el('sysfn-list'),el('action-input'),el('hint'),el('display-p-layer'),
            document.querySelectorAll('.cmd-btns button'),true,true);
          gui.skipRendering = false;
          for (const line of lines) {
            const list = gui.formalSystem.propositions;
            const before = list.length;
            enter(gui.actionInput,line);
            rows.push(list.length > before ? gui.cmd.astparser.stringifyTight(list.at(-1).value)
              : [list.length,gui.hintText.textContent]);
          }
          return {rows};
        }
        const {TTGui} = await import('/js/tt/gui.js');
        const named = goal.startsWith(':=');
        const gui = new TTGui(!named,true);
        if (named) {
          gui.disableSimpleFn = gui.disableSimpleEq = false;
          gui.unlockedTypes = new Set('True False nat nat.ind Sum Sum.ind List Option'.split(' '));
          if (goal === ':=lenList') gui.unlockedTypes.add('Bool');
          if (goal === ':=sumList') gui.unlockedTypes.add('nat.add');
        }
        gui.updateTypeList(gui.unlockedTypes);
        gui.skipRendering = false;
        for (const [idx,line] of lines.entries()) {
          if (idx) el('add-btn').click();
          const input = gui.getInhabitatArray().at(-1);
          enter(input,line);
          const wrap = input.parentElement;
          rows.push([wrap.classList.contains('error') ? 'error' :
            wrap.classList.contains('infering') ? 'pending' : 'ok',wrap.textContent]);
        }
        const pass = named ? gui.queryDefPuzzle(goal.slice(2))
          : goal === 'tt' ? undefined : gui.queryType(goal);
        if (id.startsWith('25')) {
          // Compare the first pair before and after unfolding the pending definition.
          const {ASTParser} = await import('/js/tt/astparser.js');
          const parser = new ASTParser();
          const name = lines[0].split(':=')[0].trim();
          const pair = lines.find(line => line.startsWith('('));
          const check = ast => {
            try { gui.core.checkType(ast,[],false); return 'ok'; }
            catch (e) { return String(e); }
          };
          const cached = check(parser.parse(pair));
          const ast = parser.parse(pair);
          gui.core.expandDef(ast,[],new Set([name]));
          const expanded = parser.stringify(ast);
          return {rows,cached,expanded,rechecked:check(ast)};
        }
        return {rows,pass};
      }, {id,goal,lines});
      out(id,goal,JSON.stringify(result));
    }
  } finally { await browser.close(); }
}
