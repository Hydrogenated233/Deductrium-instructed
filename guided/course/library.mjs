export const chapters = [
  ['prologue','序章','开始形式证明'],['logic','第一章','命题逻辑'],['first','第二章','一阶逻辑'],
  ['sets','第三章','公理化集合论'],['arithmetic','第四章','自然数与数论'],['numbers','第五章','从整数到实数'],
  ['types','第六章','类型与证据'],['induction','第七章','归纳与程序构造'],
  ['hott','第八章','路径与同伦'],['cardinal','第九章','有限与无限']
].map(([id,label,title])=>({id,label,title}));
export const chapterIntros = {
  prologue:['读懂第一张推导表','把一道题读成三个问题：目标是什么，手上有哪些行，哪条规则能把已有的行变成下一行？本章要从两条公理推出 a→a。把前两步接起来的推理规则（inference rule）是 mp。可以先在右侧试一次公理替换，再回头看整条推导怎样接起来。'],
  logic:['从一份证明到一族证明','先把带参数的推导录成规则。学到合取（conjunction）A∧B 时，问自己两件事：要证明它，手上需要什么？已经证明它，又能取出什么？换成析取（disjunction）A∨B，再试一次。这次如果想推出 C，就要说明无论 A 还是 B 成立，都能得到 C。'],
  first:['读清量词管到哪里','看到 ∀x 或 ∃x，先圈出这个量词管到的那段公式。要直接证明 ∃x P(x)，可以挑一个对象 a，再证 P(a)。反过来，如果已知 ∃x P(x)，你只知道有某个对象满足 P。可以暂时称它为 a，却不能指定它就是自己喜欢的那个对象。'],
  sets:['用成员关系搭出数学对象','在公理化集合论（axiomatic set theory）里，想给一个集合起名字，先得说明它确实存在。例如，要把两个集合共有的元素收在一起，可以先取其中一个集合，再筛出也属于另一个集合的元素。本章还会用集合表示有序对、函数和自然数。遇到构造题，先确定已有的母集以及希望留下哪些元素。'],
  arithmetic:['把数论证明切成可复用的引理','先看加法和乘法对哪个参数递归，再用归纳证明适用于所有自然数的结论。长证明可以拆成能单独证明、反复引用的引理（lemma）。比如，要证明 3 整除 12，可以找一个自然数 k，使 3×k=12。取 k=4 就行。到了素数无限问题，可以分别做公共倍数、最小因子和最后的反证，每个中间结论都能单独核对。'],
  numbers:['为什么要扩充数系','在自然数中，2+x=1 无解。把自然数对 (1,2) 看作差 1−2，就能为这个方程构造一个整数解。到了整数中，2×x=1 又无解，这时可以用整数对表示分数。接下来，要在有理数之间标出 √2 的位置，可以把它左边的有理数收成一个集合。每次引入新数，先问怎样判断两种写法表示同一个数，再检查换一种写法会不会改变运算结果。'],
  types:['读出一个目标需要什么证据','先看 true : True，冒号说的是“左边这一项具有右边这个类型”。接着构造恒等函数（identity function）：给它什么输入，它就原样返回。再比较后面几种类型各需要什么样的证明。读到相等时，区分内核直接算出的相同结果与题目要求构造的相等路径。'],
  induction:['让数据的构造方式决定证明的分支','先看数据是怎样构造的。一个自然数或者是零，或者是某个自然数的后继。一个列表（list）或者是空表，或者由一个元素和余下的列表构成。树的一个节点还可能有一族子树。每个分支先写输入、可用的归纳假设和返回类型，再补表达式。遇到要求给函数命名的练习，工作台还会代入样例，检查定义算出的结果。'],
  hott:['从端点开始读路径','在同伦类型论（homotopy type theory）中，可以把 p : x = y 读成一条从 x 到 y 的路径。先写下两个端点，再看题目要沿哪条路径移动。到了圆周 S¹，除了要给基点选一个像，还要说明绕一圈后，那条回路被函数送到哪条路径。'],
  cardinal:['用编码与解码比较大小','先从 Fin 0、Fin 1、Fin 2 列出可选的值。当目标是两个类型等价时，分别写出编码、解码和两个往返等式。所有从 A 到 B 的函数合在一起，形成函数空间（function space）。若有人声称能把一个无限函数空间里的函数列成一张表，可以试着沿对角线造一个表里没有的函数。']
};
export const kindLabel={p:'命题',d:'规则',t:'类型','t:=':'定义'};
const routeRevision=2;
// Keep the original progression priority for proof replay and save recovery.
// Chapter order controls presentation only. Section IDs are also save keys.
// The third column records a former entrance only when it differs, for migrating old saves.
const sectionEntrances=[
  ['pro-first',[]], ['logic-macro',[37]], ['logic-neg',[82]],
  ['logic-connect',[117],[250]], ['logic-meta',[82],[139]], ['logic-rewrite',[139,208],[208]],
  ['first-scope',[82]], ['first-sub',[335]], ['first-eq',[363]], ['first-quant',[335],[393]],
  ['sets-ext',[403],[393]], ['sets-build',[443]], ['sets-pairs',[505],[515]],
  ['sets-int',[567],[564]], ['sets-omega',[663],[515]], ['sets-infinite',[559],[609]], ['sets-experiment',[443]],
  ['arith-rec',[403],[393]], ['arith-ind',[707]], ['arith-order',[728]], ['arith-prime',[733],[739]],
  ['arith-signed',[581,575],[575,707]], ['arith-experiment',[728]],
  ['arith-fractions',[763]], ['arith-cuts',[2810]], ['arith-limits',[2810]],
  ['tt-values',[37]], ['tt-functions',[811]], ['tt-connectives',[907],[826]],
  ['tt-elimination',[875],[826]], ['tt-equality',[857],[826]],
  ['tt-nat',[1008],[826]], ['tt-even',[1039],[1030]], ['tt-algebra',[1026],[1059]],
  ['tt-int',[1134],[1668]], ['tt-list',[1023],[1030,918]], ['tt-tree',[1059],[1588]],
  ['tt-transport',[1134],[862]], ['tt-equivalence',[941],[1136]], ['tt-levels',[1161]],
  ['tt-univalence',[1161],[1435]], ['tt-circle',[1132],[1136]], ['tt-winding',[1154,1655],[1154,1219]],
  ['tt-trunc',[1435]], ['tt-interval',[968],[1136]], ['tt-higher',[977],[1154,1385]],
  ['tt-finite',[1008,918],[1030,1161]], ['tt-infinite',[1030,1161]]
];
export function newBook(){
  return {section:null,question:null,layer:'fs',bookmarks:[],markedQuestions:[],recentQuestions:[],passed:[],historical:[],legacyTools:[],
    opened:[],hints:{},notes:{},positions:{},drafts:{},disclosures:{},preview:false,version:1,routeRevision};
}
export function buildLibrary(catalog,sections,fsLesson,ttLesson){
  const byId=new Map(), bySection=new Map(sections.map(s=>[s.id,[]]));
  for(const q of catalog){
    const info=(q.kind==='p'||q.kind==='d'?fsLesson:ttLesson)(q);
    if(!info||!bySection.has(info.section)||!info.steps?.length) throw Error('缺少教材或提示：'+q.id);
    const record={...q,...info};byId.set(q.id,record);bySection.get(info.section).push(record);
  }
  const definitions=new Map([...byId.values()].filter(q=>q.kind==='t:=').map(q=>[q.name.slice(2),q]));
  const namedInputs=new Map(),usesOfDefinition=new Map();
  for(const q of byId.values()){
    if(!q.kind.startsWith('t'))continue;
    const words=new Set((q.statement||q.target).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[]);
    const sources=[...words].map(name=>definitions.get(name)).filter(source=>source&&source!==q);
    if(sources.length)namedInputs.set(q.id,sources);
    for(const source of sources){
      if(!usesOfDefinition.has(source.id))usesOfDefinition.set(source.id,[]);
      usesOfDefinition.get(source.id).push(q);
    }
  }
  const sectionMap=new Map(sections.map(s=>[s.id,s]));
  const gates=new Map();
  for(const s of sections){
    const questions=bySection.get(s.id);
    const key=s.gate??s.gateLine;
    if(key==null)continue;
    const gate=questions.find(q=>q.id===key||q.name===key||q.sourceLine===Number(key));
    if(!gate)throw Error('小节关键题不在本节：'+s.id+' / '+key);
    gates.set(s.id,gate);
  }
  const byChapter=new Map(chapters.map(ch=>[ch.id,sections.filter(s=>s.chapter===ch.id)]));
  const byLine=new Map([...byId.values()].map(q=>[q.sourceLine,q]));
  const proofIds=lines=>lines.map(line=>byLine.get(line).id);
  const prerequisites=new Map(sectionEntrances.map(([id,lines])=>[id,proofIds(lines)]));
  const routeSections=sectionEntrances.map(([id])=>sectionMap.get(id));
  const routeKeys=new Set([...prerequisites.values()].flat());
  function retainPreviousAccess(book,savedRevision){
    if(savedRevision>=routeRevision)return;
    const completed=new Set([...book.historical,...book.passed]);
    const opened=new Set(book.opened);
    for(const [id,,oldLines] of sectionEntrances){
      if(oldLines&&proofIds(oldLines).every(q=>completed.has(q)))opened.add(id);
    }
    book.opened=[...opened];
    book.routeRevision=routeRevision;
  }
  function isOpen(section,book){
    const required=prerequisites.get(section.id)||[];
    return book.opened.includes(section.id)||required.every(id=>book.passed.includes(id)||book.historical.includes(id));
  }
  function recover(book){
    const proof=new Set([...book.historical,...book.passed]);
    const tools=new Set(book.legacyTools);
    const open=new Set(book.opened);
    const recovered=new Set();
    function openWithFoundations(id){
      if(recovered.has(id))return;
      recovered.add(id);
      open.add(id);
      for(const required of prerequisites.get(id))openWithFoundations(byId.get(required).section);
    }
    for(const s of routeSections){
      if((s.legacy||[]).some(t=>tools.has(t))||bySection.get(s.id).some(q=>proof.has(q.id)))openWithFoundations(s.id);
    }
    book.opened=[...open];
  }
  function resumeAfterImport(book){
    const completed=new Set([...book.historical,...book.passed]);
    const available=routeSections.filter(s=>isOpen(s,book));
    const toolOrder=new Map(book.legacyTools.map((id,i)=>[id,i]));
    const proofOrder=new Map(book.historical.map((id,i)=>[id,i]));
    function latest(ids,order){return Math.max(-1,...ids.map(id=>order.get(id)??-1))}
    const ranked=available.map(section=>{
      const questions=bySection.get(section.id);
      return {section,questions,tool:latest(section.legacy||[],toolOrder),proof:latest(questions.map(q=>q.id),proofOrder)};
    }).sort((a,b)=>b.tool-a.tool||b.proof-a.proof);
    for(const {section,questions} of ranked){
      const nextEntrance=questions.find(q=>routeKeys.has(q.id)&&!completed.has(q.id));
      if(nextEntrance)return nextEntrance;
      const key=gates.get(section.id);
      if(key&&!completed.has(key.id))return key;
      const exercise=questions.find(q=>!q.challenge&&!completed.has(q.id));
      if(exercise)return exercise;
    }
    return byId.get('aa');
  }
  return {byId,bySection,sectionMap,gates,byChapter,prerequisites,routeSections,routeKeys,isOpen,recover,retainPreviousAccess,resumeAfterImport,
    namedInputs,usesOfDefinition};
}
