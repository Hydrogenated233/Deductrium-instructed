const ink = 'var(--ink)', accent = 'var(--solid)', muted = 'var(--rule)';
function label(x,y,s,size=15,fill=ink) {
  return '<text x="'+x+'" y="'+y+'" text-anchor="middle" fill="'+fill+'" font-size="'+size+'" font-family="Georgia, Microsoft YaHei, serif">'+s+'</text>';
}
function line(x,y,u,v,color=muted,dash='') {
  return '<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="'+color+'" stroke-width="2" stroke-dasharray="'+dash+'"/>';
}
function ring(x,y,r,fill='var(--paper)',stroke=muted) {
  return '<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+fill+'" stroke="'+stroke+'" stroke-width="2"/>';
}
function node(x,y,s,r=19) {return ring(x,y,r)+label(x,y+5,s);}
function box(x,y,w,h,s,accent=false) {
  return '<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="2" fill="'+(accent?'var(--selected)':'var(--paper)')+'" stroke="'+(accent?ink:muted)+'"/>'+label(x+w/2,y+h/2+5,s);
}
// The two occurrences of a are the same premise. Keep both premises
// fixed while tracing b from the consequent to the result of mp.
function implication(step) {
  const premise = label(121,40,'a',27) + label(192,40,'a',27)
    + label(220,40,'→',24) + label(249,40,'b',27);
  const bar = line(93,60,277,60,ink) + label(304,65,'mp',17);
  const result = label(185,96,step===2?'b':'?',27,step===2?ink:muted);
  const mark = (x,y) => line(x-10,y,x+10,y,ink);
  const marks = step===1 ? mark(121,46)+mark(192,46)
    : step===2 ? mark(249,46)+mark(185,102) : '';
  return premise + bar + result + marks;
}
const configs = {
  implication:['推理图解 · 分离规则',['辨认条件','对齐前件','读出结论'],['横线上方是两个前提。它们有哪些相同的部分？','左边的 a 正好是右边 a → b 的前件。','结论是箭头右边的 b。使用 mp 时，先选 a → b 所在的行，再选 a。'],implication],
  rules:['规则组合',['查看规则','传递结论'],['左边两条推导共享中间命题 b。','从 a 得到 b 后，就有了第二次推理所需的前提。'],i=>node(57,60,'a')+line(78,60,172,60)+node(193,60,'b')+line(214,60,308,60)+node(330,60,i?'c':'?')+label(125,44,'a → b')+label(258,44,'b → c')],
  scope:['量词的作用域',['查看 x','查看 y'],['∀x 约束括号内部的 x；外面的 x 仍是自由出现。','y 在括号内自由出现。把它换成 x 会让原本自由的出现被捕获。'],i=>box(16,37,108,44,'P(x)  ∧')+box(142,27,222,64,'∀x. Q(x, y)',true)+label(i?291:180,109,i?'y 自由':'x 被 ∀x 约束',14,accent)],
  sets:['逐元素看集合',['选左侧点','选交集点','选右侧点'],['这个元素属于 A，未落在 B 中。','这个点在两个圆重叠的地方，同时属于 A 和 B。','这个元素属于 B，未落在 A 中。'],i=>ring(160,59,49,'var(--selected)')+ring(226,59,49,'color-mix(in srgb,var(--rule) 35%,transparent)')+label(135,29,'A')+label(249,29,'B')+ring([142,193,244][i],64,5,accent,accent)],
  pairs:['有序对的分量',['原来次序','交换次序'],['取第一投影得到 a，第二投影得到 b。','交换两个位置后，第一投影成为 b。'],i=>box(131,10,116,37,i?'(b, a)':'(a, b)',true)+line(156,48,87,82)+line(223,48,299,82)+label(75,101,'Pr1 = '+(i?'b':'a'))+label(307,101,'Pr2 = '+(i?'a':'b'))],
  integer:['整数的两种表示',['看 −1','看 0','看 +1'],['自然数对 (0,1) 表示差 −1；类型层的 neg 0 也表示 −1。','(1,1) 和 (0,0) 都表示零，因为两对数的差都是 0。类型层用 0Z 表示它。','(1,0) 表示 +1；在类型层是 pos 0。'],i=>line(44,66,345,66)+[0,1,2,3,4].map((n)=>line(57+n*69,61,57+n*69,71)+label(57+n*69,92,String(n-2))).join('')+ring(126+i*69,65,6,accent,accent)+label(126+i*69,42,['neg 0','0Z','pos 0'][i])],
  ordinal:['从有限序数到第一个极限序数',['取后继','看极限'],['每个有限序数都有后继。','ω 收集所有有限序数，它没有一个紧挨着它的前驱。'],i=>line(38,62,352,62)+[0,1,2,3].map(n=>node(49+n*54,62,String(n),15)).join('')+label(268,56,'···',24)+node(335,62,i?'ω':'…')+label(i?334:104,106,i?'极限序数':'后继序数',15,accent)],
  induction:['数学归纳法的两步',['起点','后继步'],['归纳基础要证明 P(0)。','在归纳步，任取自然数 k，假设 P(k) 成立，再证明 P(succ k)。'],i=>box(12,43,74,38,'P(0)',!i)+line(97,62,123,62)+box(125,43,78,38,'P(k)',!!i)+line(204,62,245,62)+box(246,43,121,38,'P(succ k)',!!i)],
  diagonal:['对角线上的反例',['第 0 项','第 1 项','第 2 项'],['新序列在第 0 项与第 0 行不同。','在第 1 项与第 1 行不同。','对任意行 n，都可以指出一项 n 使它与新序列不同。'],i=>[0,1,2].map(r=>label(60,32+33*r,'f '+r)+[0,1,2].map(c=>box(92+48*c,11+33*r,39,28,String((r+c+(r===1?1:0))%2),r===i&&c===i)).join('')).join('')+label(303,60,'g('+i+') = '+(i===1?0:1),18,accent)],
  types:['从目标找证据',['引入参数','查找返回值'],['目标是 Πx:A, A。进入函数体后，会获得局部变量 x:A。','函数体需要一个 A；上下文中的 x 恰好可用。'],i=>box(18,42,99,40,'x : A',!!i)+line(119,62,170,62)+box(174,42,189,40,i?'λx:A. x':'λx:A. ?',true)],
  pairtype:['依赖对',['看要选的数','取 n = 1'],['Σ n:nat, n=1 要你给出一个自然数 n，还要证明选的数等于 1。','选好 1 后，右边要证的是 1=1。refl 1 就是这个等式的证明。'],i=>box(14,42,124,39,i?'n = 1':'n : nat',!i)+line(139,62,181,62)+box(183,42,174,39,i?'refl 1 : 1=1':'要证 n=1',!!i)],
  list:['按构造顺序读列表',['空表','先放入 0','再放入 1'],['空表由 nil 构造。','对 nil 使用 cons 0，表头是 0。','cons 把新元素加到表头。此时表头是 1，末尾元素是 0。这里 firstList 按加入时间取最早的 0，lastList 取最近的 1。'],i=>label(190,47,['nil','cons 0 nil','cons 1 (cons 0 nil)'][i],22)+[0,1,2].slice(0,i+1).map((_,n)=>box(190-((i+1)*32)+n*64,66,58,32,n===i?'nil':String(i-n-1),n===0)).join('')],
  tree:['W 类型与分支',['叶子','一层后继','两层后继'],['叶子的子树位置构成空类型。构造叶子时，第二个参数仍要填一个以空类型为定义域的函数。','后继标签有一个子位置，要在这个位置提供一棵已有的树。','每次增加一个后继节点，都还要给出它的子树。'],i=>Array.from({length:i+1},(_,n)=>(n?line(190,21+n*35-18,190,21+n*35-8):'')+node(190,21+n*35,n===i?'0':'s',13)).join('')],
  path:['路径的方向',['正向路径','逆路径'],['p 的起点是 x，终点是 y。','inveq p 的起点是 y，终点是 x。'],i=>line(86,66,310,66)+node(76,66,'x')+node(319,66,'y')+label(197,54,i?'←  p⁻¹':'p  →',22)],
  circle:['绕行与整数',['停在基点','正向一圈','反向一圈'],['常值路径（constant path）停在 base，一圈也没有绕。','loop 回到同一个基点，对应绕数 +1。','反向走 loop 得到它的逆路径，对应绕数 −1。'],i=>ring(138,61,44,'none',ink)+ring(182,61,6,accent,accent)+label(139,69,['·','↺','↻'][i],31,ink)+label(258,55,['refl base','loop','inveq loop'][i],20)+label(258,82,'绕数  '+[0,1,-1][i],15,accent)],
  transport:['沿路径传输',['看起点纤维','沿 p 移动'],['u 的类型是 B(x)。','传输后的值 trans B p u 属于 B(y)，可以与同一纤维中的值比较。'],i=>box(18,26,118,44,i?'B(x)':'u : B(x)',!i)+box(217,26,155,44,i?'trans B p u : B(y)':'B(y)',!!i)+line(99,90,274,90)+label(185,84,'p  →')+label(77,96,'x')+label(292,96,'y')],
  square:['沿方块拼接',['先横后纵','先纵后横'],['沿上边、右边拼出一条复合路径。','沿左边、下边得到另一条复合；还需要提供说明这两条复合路径相等的证明。'],i=>line(93,23,285,23,i?muted:accent)+line(285,23,285,97,i?muted:accent)+line(93,23,93,97,i?accent:muted)+line(93,97,285,97,i?accent:muted)+[[93,23],[285,23],[93,97],[285,97]].map(([x,y])=>ring(x,y,4,ink)).join('')+label(188,67,'路径之间的路径')],
  finite:['有限类型与和',['Fin 0','Fin 1','Fin 2'],['Fin 0 是空类型。','加入 True 的唯一元素，有了一个选择。','再加入一个元素，得到两种不同的选择。'],i=>label(191,44,'Fin '+i+'  ≃  '+['False','False + True','(False + True) + True'][i],18)+Array.from({length:i},(_,n)=>node(169+48*n,80,String(n),15)).join('')]
};
export function figure(key) {
  const config=configs[key];
  if(!config)return null;
  const [title,states,notes,draw]=config;
  const el=document.createElement('figure'); el.className='visual';
  const head=document.createElement('header'),name=document.createElement('span'),button=document.createElement('button');
  name.textContent=title; head.append(name,button);
  const diagram=document.createElementNS('http://www.w3.org/2000/svg','svg');
  diagram.setAttribute('viewBox','0 0 380 119');diagram.setAttribute('role','img');
  const caption=document.createElement('figcaption');caption.setAttribute('aria-live','polite');el.append(head,diagram,caption);
  let i=0; function paint(){diagram.innerHTML=draw(i);diagram.setAttribute('aria-label',key==='implication'?'由 a 和 a → b 推出 '+(i===2?'b':'待求结论')+'，'+states[i]:states[i]);caption.textContent=notes[i];button.textContent=states[(i+1)%states.length]+' ›';}
  button.onclick=()=>{i=(i+1)%states.length;paint()};paint();return el;
}
