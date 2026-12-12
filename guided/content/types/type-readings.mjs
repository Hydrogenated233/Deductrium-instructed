// Supplementary lectures. Examples are written in the text's mathematical notation.
const bookSource={title:'The HoTT Book · 第 8 章',url:'https://homotopytypetheory.org/book/'};
export const readings=[
  {section:'tt-circle',title:'造一个函数，能看见圆周上的路',paragraphs:[
    '定义 Bool→A 的函数，指定 0b、1b 的像就够了。圆周有一个基点 base 和一条生成环 loop : base=base。要定义 f:S1→A，先选 b:A 作为 f(base)，再选 l:b=b 作为 ap f loop。这就是 rec_S1 接收的两项数据。'
  ],example:'b : A，l : b=b\nf = rec_S1 b l\nf base = b，ap f loop = l'},
  {section:'tt-circle',exercise:1425,title:'用布尔翻转检测非平凡的环',paragraphs:[
    '取 A 为宇宙 U，b 为类型 Bool。如果 l 取 refl Bool，沿生成环传输布尔值会保留原值。现在让 0b 变成 1b，让 1b 变成 0b。翻转两次恰好恢复原值，因此翻转是 Bool 的自等价。用泛等公理把它变成一条 Bool=Bool 的路径，作为 rec_S1 的环参数。',
    '现在可以检验一个猜想。若 loop 等于 refl base，沿二者传输同一个 0b 应有相同结果。沿自反路得到 0b，沿 loop 则由递归的环计算律和泛等的传输律得到 1b。两个布尔构造子有别，因此这两条路有别。这个测试只能看出绕数的奇偶。两圈和零圈都把 0b 送回 0b，要区分它们得换用整数纤维。'
  ]},
  {section:'tt-trunc',title:'为什么截断了的 Bool 不能用来统一选颜色',paragraphs:[
    '单看 [[Bool]]→Bool，可以写一个恒取 0b 的函数。换成 ΠA:U,[[A]]→A，同一个程序就得适用于每个类型 A，而且选择必须与类型之间的路径相容。即使限定 A 是集合，也要满足这个条件。'
  ]},
  {section:'tt-trunc',exercise:1375,title:'翻转与统一选择的矛盾',paragraphs:[
    '假设有这样的程序 choose。取 A=Bool，在要求集合性的版本中也给出 isSet Bool 的证明，以下省略这个参数。令 b=choose Bool [0b]。沿布尔翻转对应的宇宙路径传输，先翻转输入再选值得到 choose Bool [1b]，先选值再翻转得到 flip b。依赖函数与传输相容，所以这两个结果相等。',
    '但 [1b] 与 [0b] 在 [[Bool]] 中相等，所以 choose 在这两个输入上的结果也相等。于是 b 必须等于 flip b。对 b 的两个构造子分别检查，每个都会得出 0b=1b 或它的逆。Bool 自身满足 isSet，这个反例也适用于题目只要求为集合统一作选择的版本。'
  ]},
  {section:'tt-levels',title:'固定基点以后，终点能动和不能动的差别',paragraphs:[
    '固定圆周的基点 base 后，refl base 和 loop 都是 base=base 的元素。比较它们时，两个端点已经固定。若改为比较 (base,refl base) 和 (base,loop)，终点也成了依赖对的一部分。',
    '一般地，固定 x:A，考虑所有 (y,p)，其中 y:A，p:x=y。这样的依赖对组成路径总空间（total space of paths）。投影到第一项只留下终点 y，便看不出 p 是怎样到达它的。',
    '例如 A 取 Bool 时，两个布尔值都可以当作终点来讨论。但从固定的 x 出发，哪些终点真的能和一条路径配成一对？这和问 Bool 有几个值不同。'
  ],example:'固定终点　p : x=y\n允许终点变化　(y,p) : Σy:A, x=y'},
  {section:'tt-transport',title:'为什么依赖对相等时会多出一次传输',paragraphs:[
    '设 B 是类型族，(x,u) 和 (y,v) 是两个依赖对。即使给定 p:x=y，工作台仍把 u 和 v 分别看作 B(x) 和 B(y) 的元素。',
    '沿 p 传输 u，得到 trans B p u : B(y)。这时才能问它和 v 是否相等。若 B 是常类型族，两项原本就属于同一类型，但仍要说明沿 p 传输对值有什么影响。',
    '再看 B(x) 为 base=x 的情形。此时 u 是一条从 base 到 x 的路径，传输后的值要从 base 走到 y。若把 B(x) 换成 x=base，传输后的路径就得从 y 出发。写复合时，先核对哪一个端点随下标变化。'
  ],example:'p : x=y，u : B(x)，v : B(y)\nq : trans B p u = v'},
  {section:'tt-equivalence',title:'用两个布尔值检查一份等价证据',paragraphs:[
    '定义 f:Bool→Bool，令 f(0b)=1b、f(1b)=0b。要证明 f(f(x))=x，可以按 x 的两个构造子分类。翻转两次后，两个分支的等式都能直接算出来。',
    '把这份证明记为 h。取 f 作正向函数，也取 f 作左逆和右逆。工作台要求 x=f(f x)，而 h x 的方向是 f(f x)=x，所以要用它的逆路径。',
    '再看 Bool→True 和 True→Bool。两个方向都能写出函数，但从 Bool 出发，两个输入到了 True 里已经无法区分。回程无论选哪个布尔值，都不能同时还原两个输入。'
  ]},
  {section:'tt-winding',title:'从一条环路读出整数',paragraphs:[
    '设 C 是圆周上的整数覆盖。基点纤维 C(base) 是 Z。沿生成环传输时，整数变成它的后继。反向传输时，它变成前驱。走完一圈，回到的纤维还是同一个，里面的整数却变了。',
    '给定 p:base=x，编码 encodeₓ(p) 属于 C(x)。在基点处，自反路径的绕数是 0，正绕一次是 1，逆绕一次是 −1。即使没有把 p 写成若干个 loop 的复合，仍然可以讨论它的编码。'
  ],example:'encodeₓ : (base=x) → C(x)',source:bookSource},
  {section:'tt-winding',exercise:1280,title:'从整数还原以基点出发的路径',paragraphs:[
    '反方向先处理基点。将 0Z 送到常值路径，将正数送到反复复合的 loop，将负数送到反复复合的逆环。随后对圆周做归纳，把这张表推广成 decodeₓ:C(x)→(base=x)。环上的相容性要比较“先把整数移到后继再解码”和“先解码再接上环”；用路径复合和整数幂的递推律处理正、零、负边界。'
  ],source:bookSource},
  {section:'tt-winding',exercise:1282,title:'检验编码和解码的两次往返',paragraphs:[
    '从路径 p 出发，要证 decode(encode(p))=p。先让终点 x 随 p 一起变化，再用路径归纳把问题化到 p=refl。从整数 n 出发，要证 encode(decode(n))=n。在基点对 n 归纳，正向走一步用后继律，反向走一步用前驱律。若要推广到任意终点，还得用圆周归纳检验环分支。'
  ],source:bookSource},
  {section:'tt-levels',title:'自然数的相等证据为何唯一',paragraphs:[
    '比较自然数 2 和 3 时，计算可以回答它们是否相等。把 3 换成 2，问题就多了一层。即使已有 refl 2，若再给一条 p:2=2，凭什么说它等于 refl 2？',
    '本节用类型记录比较结果。以 2 和 3 为例，code_nat 2 2 算成 True，code_nat 2 3 算成 False。前者有一个标准值 true，后者没有值。',
    '要让这张比较表说明路径的性质，必须弄清它保留了多少信息。若两条路径的编码相同，解码所得的路径与原来各自的路径有什么关系？把 2 换成题中的 2027，这个问题依然存在。'
  ]},
  {section:'tt-interval',title:'区间的端点和生成路径',paragraphs:[
    '给定 g:I→B，两个端点的像是 g(0I)、g(1I)，连接它们的路径是 ap g segI。给定 f:S1→B，生成环的像则必须从 f(base) 回到 f(base)。'
  ]},
  {section:'tt-interval',exercise:1410,title:'把一族逐点路径合成一条函数路径',paragraphs:[
    '已知 m(x):f(x)=g(x)。固定 x，用区间消去定义 hₓ:I→B。左端点取 f(x)，右端点取 g(x)。若使用 ind_I，还要在路径分支中把常类型族的传输路径接在 m(x) 前面。',
    '把两个参数的顺序交换，定义 H(i)=λx.hₓ(i)。这样每个区间点都对应一个从 A 到 B 的函数。由端点计算规则，H(0I)(x) 化成 f(x)，H(1I)(x) 化成 g(x)。',
    '用 ap H segI 把区间本身的路径送入函数类型，就得到 f=g。这个构造可以在禁用内置 fnext 与 ua 的路线中使用。若题目进一步要求等价，还要验证将得到的函数路径再逐点作用时恢复原来那族路径。'
  ],example:'hₓ(0I)=f(x)　 hₓ(1I)=g(x)\nH : I → (A → B)'},
  {section:'tt-higher',title:'Hopf 两道挑战中的维数',paragraphs:[
    'Hopf 纤维化（Hopf fibration）的纤维是圆周，底空间（base space）是二维球面（2-sphere）S²，总空间（total space）是三维球面（3-sphere）S³。从总空间到 S² 的映射称为 Hopf 投影（Hopf projection）。surf 是 S² 上的二维环（2-loop）。hopf1 还要再高一层，需要一条三维环（3-loop）和证明它非平凡的证据。hopf2 要给一个 S³→S² 的映射并证它与指定常值函数不等。'
  ]},
  {section:'tt-higher',exercise:1356,title:'构造 Hopf 纤维化并找出非平凡的三维环',paragraphs:[
    '把 S² 表示为圆周的悬挂。悬挂有南北两点，每个圆周点 z 给出一条从北到南的经线。要定义其上的类型族 H，可以在两极都取 S¹，而沿 z 对应的经线，用圆周上的乘以 z 这个自等价来粘合。把自等价交给 ua，才能得到在宇宙中粘合两份 S¹ 所需的等式。',
    '总空间的点是依赖对 (x,u)，其中 x:S² 且 u:H(x)。对 x 做投影就得到总空间到 S² 的函数。沿两极的粘合展开总空间，它由两份 S¹ 经一个 S¹×S¹ 的关系粘合而成。利用圆周乘法的可逆性换坐标，可将两张粘合映射化成两个投影，得到 Join S¹ S¹。接下来就能用本章的练习 Join S¹ S¹ ≃ Sus S² 辨认这个总空间。',
    '要证明投影保留了非平凡的三维环，还需要一段群论论证。纤维序列（fiber sequence）的正合性把 π₃(S¹)、π₃(S³)、π₃(S²)、π₂(S¹) 连起来。两端的群平凡，故投影在中间诱导同构。若能给出代表 π₃(S³) 非零元的三维环，投影后的环就代表 π₃(S²) 的非零元。写成工作台证明时，仍须构造这条环并证明它非平凡。'
  ],source:bookSource},
  {section:'tt-higher',exercise:1359,title:'用三维环区分 Hopf 投影与常值映射',paragraphs:[
    '若已构造 Hopf 纤维化，并证明它的总空间与 S³ 等价，就可以把投影写成 S³→S² 的映射。要区分它和常值映射，可以比较二者在第三同伦群上的作用。若已证明投影把一个非零元送到非零元，而常值映射把它送到零，这两个函数便不可能相等。',
    '要把总空间到 S³ 的等价、环空间上的诱导映射、非零元及反设导出的等式分别证出，再合成最后的证明项。'
  ],source:bookSource},
  {section:'tt-finite',title:'排列中的末位和其余位置',paragraphs:[
    '看 0、1、2 的两个排列 (1,2,0) 和 (2,1,0)。它们的末项都是 0，前两项也都用了 1 和 2。只知道末项和剩下的两个值，能分辨这两个排列吗？'
  ]},
  {section:'tt-finite',exercise:1582,title:'为何排列数的递推里多出一个因子',paragraphs:[
    '指定 Fin 3 中最后一个元素的像 j 有三个选择。即使选定 j，其余两个元素的像还可以互换，所以还要给出一个 Fin 2 的排列。要让这句话成为等价，必须说明怎样删除 j 后重新编号。',
    '记末位为 L。在原排列的输出端交换 j 和 L，就得到一个固定 L 的排列。其他位置若也映到 L，便违反单射性。逆排列也固定 L，同样能限制在其余位置上。这样才得到一对数据 (j,其余元素的排列)。',
    '解码时，先把给定的小排列延伸成固定末位的排列，再交换 j 和末位。同一个交换做两次是恒等。分别在末位、其余位置逐点验证两次往返，再用函数外延得到函数的等式。用 Fin 的积与乘法等价，就把这个递推接到阶乘。'
  ]},
  {section:'tt-infinite',title:'枚举布尔序列时怎样读表',paragraphs:[
    '把 nat→Bool 的函数写成一行，输入就是列号。若 f:nat→(nat→Bool)，则 f n 选出第 n 行，f n k 读出这一行第 k 列的布尔值。行号和列号可以相同，也可以不同。'
  ]},
  {section:'tt-infinite',exercise:1554,title:'从纸上的对角线变成一个矛盾',paragraphs:[
    '假设题中的等价存在，记从布尔序列到自然数的正向函数为 g，逆函数为 f。于是第 n 行是 f(n)。构造新序列 d，令 d(n) 为 f(n)(n) 的布尔翻转。只用自然数参数 n 和布尔消去器就能定义它。',
    '令 j=g(d)。往返律给出 d=f(j)。在同一个输入 j 上求值，得到 d(j)=f(j)(j)。展开 d 的定义，左边正是右边那个布尔值的翻转。',
    '对 f(j)(j) 分类，两种情况都会给出 0b=1b 或其逆。将等式转到 0b=1b 的方向，用在 0b 处取 True、在 1b 处取 False 的类型族传输 true，便得到矛盾。写证明时要保留往返等式，只有编号函数 g 还得不到 d=f(j)。'
  ]}
];
