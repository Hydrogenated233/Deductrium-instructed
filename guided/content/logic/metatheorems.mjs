// IDs match the rules in the original formal system. Aliases include the names of
// generated rules, so a learner can look up the notation that appeared in a proof.
export const metatheorems = [
  {
    id:'cdt', unlock:'mct', alsoUnlocksWith:['mcpt'], name:'条件演绎元定理',
    aliases:['mct','mcdt','cR','cmp','ccmp','共同前件','在假设下推理'],
    when:'手上的两行是 H→(A→B) 和 H→A。你想在 H 成立时用一次 mp，又希望结论保留 H。',
    example:'如果 p0 是 H→(A→B)，p1 是 H→A，输入 cmp 0 1 就能得到 H→B。读 cmp 时，把它拆成前缀 c 和规则 mp。再添一个 c，ccmp 就保留两层共同前件。',
    pitfall:'检查各行最外层的 H 是否相同。H→A 和 K→(A→B) 缺少这个共同条件。'
  },
  {
    id:'dt', unlock:'mdt', name:'演绎元定理',
    aliases:['mdt','>R','解除假设','最后一个前提','假设变蕴含'],
    when:'你在假设 B 下推出 C，希望把这段证明收成 B→C，供别处使用。',
    example:'在空表依次输入 hyp $0、hyp $1、.& 0 1，再用 m joinand 录下合取引入。回到空表后，输入 hyp p，再输入 >joinand 0 q，就得到 q→(p∧q)。再加一层 >，连 p 也能收进箭头。',
    pitfall:'每次移走最后一条前提。想先解除 A，就在录制时把 A 排到末尾。原规则必须至少有一个前提。'
  },
  {
    id:'idt', unlock:'midt', alsoUnlocksWith:['mcpt'], name:'逆演绎元定理',
    aliases:['midt','<R','<a1','拆蕴含','增加条件'],
    when:'一条规则的结论形如 A→B，而你的证明表里已经有 A。逆演绎会把 A 放在规则条件的末尾，今后可直接取 B。',
    example:'若 p0 是 p，输入 <a1 0 q，便得到 q→p。这里 p 填的是 a1 结论最外层的前件，q 仍可自由选取。',
    pitfall:'先看结论最外层是不是箭头。一次只移出最外层的前件，原有条件仍须提供。'
  },
  {
    id:'cmt', unlock:'mcmt', name:'组合元定理',
    aliases:['mcmt',':a1,mp','串联规则','组合规则','中间结论'],
    when:'你反复先用一条规则，再把它的结论当作下一条规则的第一个前提。组合可以把这两步录成一次。',
    example:'在 :a1,mp 中，a1 提供 A→(B→A)，正好填进 mp 的第一个条件。若 p0 是 p，输入 :a1,mp 0 q，便可直接得到 q→p。',
    pitfall:'逗号后是接收结果的规则。::a,b,c 先组合 a、b，再把组合结果交给 c。:a,:b,c 则先把 b、c 合成接收规则。c 有两个前提时，:a:b,c 分别用 a、b 的结果填入。若第一个前提要用已有证明行，写 :#:<a1,c.t，只用 <a1 填第二个前提。'
  },
  {
    id:'cpt', unlock:'mcpt', name:'命题逻辑完备性元定理',
    aliases:['mcpt','重言式','真值表','命题演算','命题骨架','自动证明'],
    when:'命题逻辑完备性（completeness of propositional logic）保证每种真假取值都成立的命题公式有形式证明。这个工具可以把这样的证明保存成规则。',
    example:'输入 mcpt ($0&$1)>$0 leftpart，规则库会新增无前提的重言式规则 leftpart。再输入 leftpart p q，证明表就会新增一行 (p∧q)→p。',
    pitfall:'若输入 p>q，取 p 真、q 假就失败。带量词或等号的数学事实需要另证；可先用命题字母代表这些子式，只提交连接词构成的那一层。'
  },
  {
    id:'q', unlock:'1st', name:'一阶逻辑公理模式',
    aliases:['mq','公理概括','量化公理','va1','vR','全称闭包'],
    when:'你要在任意 x 处使用同一个公理。给整条无前提公理加上 ∀x，就能在量词之内保留原有的命题结构。把所有自由变元都这样量化，所得公式叫全称闭包（universal closure）。',
    example:'输入 va1 x p q，得到 ∀x:(p→(q→p))。va1 的第一个参数是任取的变量，后面两个参数和 a1 一样。',
    pitfall:'q 只接受没有条件的公理模式。带有证明步骤的自录定理可以在学到 cvt 或 vt 后概括。'
  },
  {
    id:'cvt', unlock:'mcvt', alsoUnlocksWith:['mvt','met'], name:'条件概括元定理',
    aliases:['mcvt','vc','vR','vmp','逐点推理','全称条件','条件泛化'],
    when:'几条前提各自对所有 x 成立。要证明结论也对所有 x 成立，可以先想同一个 x 处该怎样推。',
    example:'如果 p0 是 ∀x:(P(x)→Q(x))，p1 是 ∀x:P(x)，输入 vmp 0 1 就能得到 ∀x:Q(x)。想想同一个 x，两条前提在它身上正好能做一次 mp。',
    pitfall:'这里每一条条件也要带 ∀x。手里只有 P(t) 时，还缺少对任意 x 的保证。'
  },
  {
    id:'vt', unlock:'mvt', alsoUnlocksWith:['met'], name:'概括元定理',
    aliases:['mvt','uR','u<a1','自由出现','#nf','全称概括','全称引入','任意对象'],
    when:'你在几个不依赖 x 的假设下推出 Q(x)。既然证明里没有对 x 作额外假定，结论就可以写成 ∀x Q(x)。',
    example:'假如 p0 是 y=y，输入 u<a1 0 x (x=x)，得到 ∀x:((x=x)→(y=y))。这里可以任取 x，因为原先的 y=y 与 x 无关。',
    pitfall:'逐条检查仍在使用的假设。若把 A 换成 x=y，假设就限制了 x。规则上的 #nf(A,x) 正是为了挡住这种概括。'
  },
  {
    id:'et', unlock:'met', name:'特称元定理',
    aliases:['met','eR','e.&1','存在量词','传递见证','存在命题','存在量词下的推理'],
    when:'已知有对象满足 P，且同一个对象满足 P 时必满足 Q，就能推出有对象满足 Q。用这条元定理得到的结论仍带存在量词。',
    example:'若 p0 是 ∃x:(P(x)∧Q(x))，输入 e.&1 0 就得到 ∃x:P(x)。其中 .&1 是取出合取左边的规则，加上前缀 e 后，满足 P 和 Q 的那个对象也满足 P。',
    pitfall:'∃x P(x) 和 ∃x Q(x) 可能分别由不同的对象满足，两条前提合起来还不够证明 ∃x(P(x)∧Q(x))。'
  },
  {
    id:'ifft', unlock:'mifft', name:'互推替换元定理',
    aliases:['mifft','等价替换','等价置换','局部改写','出现位置','ifft-EU','唯一存在'],
    when:'你已有一条无前提的 A↔B，想在一个较大公式中把 A 换成 B，同时保留整个公式改写前后的等价。',
    example:'规则 d& 给出 A∧B↔¬(A→¬B)。输入 mifft d& ((p&q)>r) 1 rewritten，规则库会新增 (p∧q)→r 与 ¬(p→¬q)→r 的互推定理。数字 1 选中第一处匹配。',
    pitfall:'mifft 要用规则库里无前提的互推规则，从左式向右式替换。序号 1 选第一处，0 表示全部。若所选位置在量词之内，还须检查代入的变量会不会被捕获。'
  },
  {
    id:'c', unlock:'mc', name:'常数定义公理模式',
    aliases:['mc','新常量','常数定义','命名见证','存在性','dc'],
    when:'要用一个常量（constant）代表满足描述 P 的对象，先得知道至少有一个这样的对象。读带前提的定义公理时，先找里面的存在量词。',
    example:'输入 mc emptybox x Vy:~(y@x)，生成 dcemptybox。先证明存在没有元素的集合，再用 mp 将这个存在性结论和 dcemptybox 的蕴含式合起来，便可推出 emptybox 没有元素。分离公理能给出这个见证。',
    pitfall:'描述中可以自由出现 x。若还留下其他自由变量，得到的对象就依赖那些参数，应考虑函数定义。要把任何符合描述的对象都认作这个常数，还须另证唯一性。'
  },
  {
    id:'f', unlock:'mf', name:'函数定义公理模式',
    aliases:['mf','函数定义','选择见证','全称存在','函数值','df'],
    when:'对象随输入而变。你想把“对每个 x 选一个满足 P(x,y) 的 y”写成一个可反复使用的函数（function）。',
    example:'输入 mf sameval x y y=x，生成 dfsameval。它的蕴含式以前件 ∀x:∃y:y=x 起步。任取 x，用 x 自己作见证，剩下 x=x。证出这个前件，再用 mp 就可推出 ∀x:sameval(x)=x。',
    pitfall:'这个模式给出带存在性前件的公理。若某个输入没有解，就不能据此断言函数处处满足性质。描述还含独立参数时，也要在输入列表中声明。'
  },
  {
    id:'prd', unlock:'mprd', name:'谓词定义公理模式',
    aliases:['mprd','谓词定义','性质简写','关系定义','dv'],
    when:'同一个条件写了许多遍，希望用一个带参数的短名字代表它，以后仍能按谓词定义（predicate definition）展开。',
    example:'输入 mprd apart x,y ~(x=y)，生成 dvapart。用它可在 apart(x,y) 与 ¬(x=y) 之间改写。后面的 Prime(n) 也是这样的简写，展开后就能看见对因子和商的要求。',
    pitfall:'新名字在定义式中不能引用自己。定义式的自由变量要列在参数中。一个谓词只表达条件，∃x apart(x,y) 的见证仍需另找。'
  }
];
