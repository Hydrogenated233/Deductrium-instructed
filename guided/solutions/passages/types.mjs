export default {
  '1305.2': [
    [0, '把 apd2 两端都写成普通路径的像', '设 r:m=n。guideBetaStart 先把 apd f m 拆成 transconst m 和 ap f m，再沿 r 把后段换成 ap f n。前段仍以 m 为下标，guideConstChange 补上 trans2 后才能改用 n。guideBetaChainLaw 核对这条复合路径恰好是 apd2 f r。'],
    [5, '认出依赖计算律多出的后段', '现在 m、n 都取自反。faceShift 是沿 r 的二维传输，faceEnd 在它后面接自反。faceChange 记录常值传输的变化，faceRegroup 调整括号。把这些只依赖 r 和点 z 的项记作 guideBetaTail，下面两侧要接上同一段。'],
    [12, '从带后段的等式读出指定面 u', 'guideBetaFactor 把 apd2 f r 写成普通的面像接 guideBetaTail。构造 guideRecTwoNew 时，给 ind_S2 的面分支也填 u * guideBetaTail。现在 guideCancelBack 就能从计算律两侧消掉公共后段。所得 guideApTwo 说明 surf 的像就是 u。'],
  ],
  '1305.3': [
    [0, '先校准基准经线', '对同一条经线 p，先抵消 p*p⁻¹ 再映射，或先映射两段再抵消，会给出两份证明。divBaseLaw 写出要比较的两个结果，guideMapDivBase 让 p 和指定的像依次化为自反。这个比较决定了下一步变换基点时要接的路径。'],
    [2, '把逐点比较变成对环的比较', '给定 h x:f x=g x，沿 p:x=y 可以先走 ap f p 再走 h y，也可以先走 h x 再走 ap g p。guideNaturalQ1305 证明两者相等。把 p 取为 loop，再把两端的基点校正移到同一侧，便能比较两族环扫出的面。'],
    [7, '把经线变成北极的环', '沿第 s 条经线南下，再沿基准经线倒回北极，把这个环映到球面就得到 guideMappedMer 的值。用经线计算律逐点比较它与 guideMerImage，在 base 处用上刚才的抵消等式。'],
    [15, '沿 loop 读出面的像', '把围成的面映回球面时，先拆出两端用于变换基点的路径。中间一段改写成 guideMappedMer 对 loop 的作用，接上 guideMerTransfer，就能用圆周计算律得到 surf。'],
  ],
  '1305.4': [
    [0, '先在路径层拆开复合', 'guideBackPathMap 先复合两个函数，再把环送过去。guideNestedPathMap 则先后做两次 ap。由 guideComposite 得到这两个函数的逐点比较。这个比较在自反路径处按定义就是自反，所以对 surf 用自然性后，只需去掉末尾的一段自反。'],
    [7, '把经线围成的面送回来', 'guideApSurfaceF 把第一程的面换成经线围成的面。把这条等式送进第二程的路径映射，得到 guideBackSurfSecondPath。接上 guideMerMap，就算出往返后的面仍是 surf。'],
    [13, '两边的面怎样作用在同一条路径上', '先用 guideIdAp 核对恒等映射也把 surf 送到 surf。沿 p 传输 h:f x=g x 时，guideEqBand 让我们倒走 ap f p，接 h，再走 ap g p。对这条公式再取一次路径的像，就能分别看见 f 和 g 贡献的面。'],
    [19, '消去方向相反的两次变化', 'h 取自反时，若两边的面相同，一边倒走的变化恰好被另一边抵消。guideDoubleRefl 先处理同一个面出现两次的情形，guideEqDoubleRefl 再允许用一条等式把两个面认作同一个。'],
    [24, '把基点处的自反延伸到球面', '用刚算出的两个面像改写往返同伦需要满足的等式。guideRoundBandZero 说明沿 surf 的二维传输没有改变基点处的自反。把等式倒过来作 ind_S2 的面分支，就得到球面上每一点的比较。'],
  ],
  '1305.5': [
    [0, '从交换方块得到传输等式', '要让 h:f x=g x 沿 p:x=y 传成 k:f y=g y，可以先证明 ap f p * k = h * ap g p。guideHomFromSquare 用 transeq 把方块换成传输等式。给定两极的比较和每条经线上的方块，guideSusHom 便能用悬挂归纳把比较延伸到所有点。'],
    [3, '把北极处的环还原为经线往返', 'guideLiftedMer 把圆周上的环送到悬挂，guideMerNormalized 则沿经线去、从基准经线回。两者在 base 处相差一次去程与回程的抵消。meridianLoopSquare 核对绕一圈后这条比较仍然成立，因而可以用圆周归纳得到 guideNormalizeHom。'],
    [9, '在南极接回基准经线', '往返后的第 s 条经线是 merid s * guideBaseMer⁻¹。在南极把比较取为 guideBaseMer，guideUnwind 就将末尾的往返消去。把所得的 guideSuspendSquare 交给 guideSusHom，就得到了整个悬挂上的往返同伦。'],
  ],
  '1348.0': [
    [0, '把空间和基点一起移动', '单独知道 a≃b 还没指定粘合点的像。把 (a,x) 视为 guidePointed 的一个元素。guidePointPath 先沿类型路径移动 x，guidePointUaTransport 再把移动后的点认作等价 e 的正向函数在 x 处的值。'],
    [5, '检查球面的基点落在北极', '给定 pr0 e x=y，guidePointUa 就得到 (a,x)=(b,y)。对取楔和的函数做 ap，得出 guideWedgeCongruent。代入 jnSphere 时，base2 的像按定义就是 North S1，最后的基点等式可直接填自反。'],
  ],
  '1348.1': [
    [0, '从左南极走到右南极', '记北极间的粘合边为 g，左右基准经线为 l 和 r。南极间的桥取 l⁻¹ * g * r。guideBridgeLaw 核对先走 g 和 r，再沿桥返回，结果正是 l。'],
    [5, '分别标出两处粘合的端点', 'guideCircleType 先把两个圆周的基点粘起来，guideSuspendWhole 再取悬挂。另一边的 guideBothSusp 先分别取悬挂，再把两个北极粘起来。guideCircleGlue 属于第一个楔和，guideSuspGlue 属于第二个。'],
    [16, '把右侧经线的两端移到左侧', 'guideLeftMer 和 guideRightMer 的两个端点各不相同。给右经线前接 guideSuspGlue，后接 guideSouthBridge 的逆，就得到与左经线同端点的 guideRightMerShift。guideMerBridge 只需在 base 核对两族经线的值相等。'],
    [25, '用对齐的经线构造两个方向的映射', 'guideSuspFMer 沿圆周楔和的粘合边把两族经线拼起来，guideSuspF 用它规定悬挂的每条经线。反向的 guideSuspG 把左右北极都送到 guideWholeNorth，北极间的粘合边因而可以映成自反。'],
  ],
  '1348.2': [
    [0, '把往返复合限制在左右两侧', 'guideCompWhole 是先经 guideSuspG 再经 guideSuspF 的复合。把定义域分别限制到两个悬挂得到 guideCompLeft 和 guideCompRight。记下两边经线以及北极粘合边的计算律，下面要逐条代入。'],
    [8, '右侧南极要接一段桥', 'guideFollowEdge 把两次映射拆开。左侧得到原经线。右侧得到前接粘合边、后接桥的逆的经线，因此在右南极的同伦值取 guideSouthBridge。用 guideUnwind 抵消最后两段，左右两侧的方块就都能交给 guideSusHom。'],
    [14, '核对粘合边后用推出归纳', '往返将北极间的粘合边映成自反。左北极的比较是自反，右北极的比较是原粘合边，沿边传输正好从前者到后者。用 ind_True 从 true 推到全部粘合参数，再把这个条件和两侧同伦交给 ind_Pushout。'],
  ],
  '1348.5': [
    [0, '去掉右侧经线前的绕行', 'guideApJoin 把北极间的粘合路径和右侧经线分开映射，前一段映成自反，便只留下右侧经线。guideDropBridge 则说明，若一条路径接上桥的逆后不变，桥就等于自反。'],
    [5, '用基准经线确定桥的像', '先用 guideBaseMove 对齐两条基准经线，再映射 guideMerBridge，就会发现走完右侧基准经线后倒走 guideBridgeImage，结果仍是原经线。消去经线可知桥映成自反。'],
  ],
  '1350.1': [
    [0, '把两条粘合边接成一条经线', 'guideBOut 把左侧的 0b、1b 送到北极、南极，右侧的每个 z 都送到南极。反向的 guideBInv 沿 0b 到 z 的边出发，再倒走 1b 到 z 的边。这样每个 z 都给出一条从 0b 到 1b 的路径。'],
    [8, '把经线送出再送回', '用 guideMapDivBranch 分别算去程和回程的像。去程是 merid z，回程是南极处的自反。右单位律去掉自反，guideBSusEdge 就把往返后的经线认回原经线。两极都固定，用 guideEdgeUnit 补齐方块，交给 guideSusHom。'],
    [13, '右顶点要从 1b 走回去', '联结上往返后，右侧的 v 落在左侧的 1b。用边 guideBJoinR a v 从这里回到 v。现在还要检查从 0b 和 1b 出发的两条边各自怎样与这条比较相接。'],
    [16, '分开检查 0b 与 1b 两个方块', '从 0b 出发时，用 guideUnwind 抵消刚刚倒走又正走的 1b 边。从 1b 出发时，前一段已是自反，接上的正好是原边。用布尔归纳合并两支，再让 joinBoolSeam 把方块换成推出所需的传输等式。'],
  ],
  '1350.2': [
    [0, '按右端点收集粘合边', '对每个 y，jnRead 取右端点的像作锥顶，把所有通向它的边的像收在一起。反向构造 jnMake 时，右侧函数取各锥的第一分量，连接 x 和 y 的路径取第二分量在 x 处的值。'],
    [7, '分别还原函数和锥', '重建的函数在左右两侧都取原值，jnEtaBeta 再核对每条粘合边，便可用 jnExt 比较整个函数。反过来，锥顶保持不动，jnConePath 用同一条计算律逐条还原通向锥顶的路径。'],
  ],
  '1350.3': [
    [0, '把三项依赖数据拆开一次', 'jnThree 把 x、y、z 存成 (x,(y,z))，其中 y 的类型可以依赖 x，z 的类型还可以依赖 y。jnIndThree 连用两次数对归纳，让证明只需处理这三个参数。令它们依次为北极像 n、南极像 s 和经线族 k，就得到 jnPack 与 jnIndPoles。'],
    [5, '核对悬挂函数和经线数据的往返', 'jnOpen 从函数 f 读出两极的像和路径 x ↦ ap f (merid x)，jnClose 再用这些数据造出函数。由 guideApSus 逐条还原经线。函数这一侧用 guideSusHom，数据这一侧用 jnIndPoles 拆包，固定 n、s 后只需证明两族经线相等。'],
    [11, '让可逆变换作用在一族数据上', 'jnIso 为指定的函数记录逆函数和两条往返律。jnCompose 把两次变换的逆按相反次序复合，jnFamily 则在每个输入处分别取逆，再把逐点的往返律合起来。'],
    [16, '分别替换依赖数对的两个分量', 'jnFibers 保留第一分量 x，只在 x 对应的纤维里换掉第二分量。jnBase 则把 x 换成 f x，第二分量本来就在 f x 处的纤维里，用等价归纳即可验证往返。'],
  ],
  '1350.4': [
    [0, '把两极的值放进各自的纤维', '现在类型 b w 会随悬挂上的点 w 改变。给定北极的 u 和南极的 v，jnMeridianLaw 要求 trans b (merid x) u=v。此时 jnDepHom 比较的是 apd 而非普通的 ap，连起点处的比较也要沿同一条经线传输。'],
    [4, '经线上的依赖计算律也能还原数据', 'jnDread 读出两端的值和 apd f (merid x)，jnDmake 用它们作悬挂归纳的三个分支。要在数据一侧核对往返，jnDround 用 jnIndThree 拆出 u、v、k，再让 apd_merid 逐个还原 k x。'],
  ],
  '1350.5': [
    [0, '把传输条件化成两条路径相等', '当 v 自反时，对边 e 作归纳，jnWall 就只要求 u 等于自反，正反两个方向都只需把等式反向。再沿 v 归纳，等式右边的 u 就换成了 jnDiv 算出的路径。'],
    [6, '逐条比较经线与同一条路径', '固定锥顶 z，jnRawMap 从通向 z 的路径族中读出两极的路径 u、v 和每条经线上的传输条件。jnTidy 逐条改写这些条件，说明所有经线的像都等于先走 u 再倒走 v 的路径。'],
    [10, '把每条经线的条件合成一族', 'jnSide 的元素逐条给出传输条件。jnRim 的元素逐条证明经线的像等于同一条路径。把 jnNorm 和它的逆数据 jnNormIso 传给 jnFamily，便得到两族条件的整体变换 jnTidy。'],
  ],
  '1350.6': [
    [0, '锥顶中哪些数据可以忘掉', 'jnBox 依次记录锥顶 z、到达它的 u:n=z 与 v:s=z，以及证据 t:b z v u。jnBoxOut 只留下路径 jnDiv d n s z v u 和转换后的证据。路径从 n 到 s，几何上就是走 u 再倒走 v。'],
    [4, '重建时把锥顶选在南极像 s', '给定路径 r:n=s，取 z=s、u=r、v=refl s。此时 jnDiv 按定义算回 r。用证据变换的逆取回 t，便是 jnFill。jnBoxRight 固定 r，只在第二分量使用往返律。'],
    [6, '为什么任意锥顶都能还原', '先把 v 取成自反，jnBoxBase 在固定的 z、u、v 上只比较最后的证据。再让 z 随 v 一起变，jnBoxAt 便覆盖任意锥顶。jnIndBox 把 (z,u,(v,t)) 拆开，最终可把 jnBoxAt 直接交给它。'],
  ],
  '1350.7': [
    [0, '把每个锥顶换成两极之间的路径', 'jnCode 先读出锥在两极和经线上的数据，再用 jnTrim 消去锥顶及南极到锥顶的边。jnFirst 对每个 y 都做这次变换，jnSecond 再把悬挂上的函数换成两极的像和经线族。'],
    [10, '把路径之间的等式当作联结的粘合边', 'jnMiddle 记录两极像 n、s，左侧每个 x 对应的经线，以及右侧每个 y 给出的锥。两侧的值都在 n=s 里，锥的边比较的是两条路径。jnUnpack 正好用这些比较构造 Join a b→(n=s)。'],
    [14, '沿用联结函数的两条往返律', 'jnMergeLaw 要把整份中间数据读回来。先按 jnExtra 拆出附加的锥族，再用 jnIndPoles 固定 n、s。这时只剩联结函数的读写往返，用 jnRound 即可。反方向则把 jnEta 的函数等式送进 jnPack。'],
  ],
  '1350.8': [
    [0, '把锥族改写成新悬挂的经线', 'jnPairMap 先转换各个锥，再取出两极和原来的经线。jnOuter 接着用 jnUnpack 把经线的索引从 a 扩充到 Join a b，两极的像保持不变。'],
    [5, '把三次变换合成函数空间的等价', 'jnRead 先拆开原函数，jnOuter 将数据换成新悬挂的两极和经线，jnClose 再还原成函数。按相反次序依次取逆，就得到 jnTransform 的逆函数。'],
  ],
  '1350.11': [
    [0, '把锥变成新悬挂的一条经线', '固定 y 后，从北极像走到 g y，再倒走南极像通往 g y 的路径。jnArc 用这条路径作新锥顶，用 jnLaw 比较每条旧经线和它。jnNet 把经线以及这些锥拼成定义在 Join a b 上的函数。'],
    [2, '证明后接 h 与变换经线可以交换', 'jnMapCones 先指定要比较的两族锥。左侧的比较来自复合函数的 ap，右侧的比较由 jnDivMap 给出，粘合边的方块交给 jnLawMap。jnNetMap 收齐这三项，jnNatural 再把它们延伸到整个悬挂。'],
    [5, '代入联结自身的包含映射', '把左右函数取为两个包含映射，路径取生成边 jnGen，得到从 jnDest 到 jnSource 的映射 jnUniversal。代入 jnNatural 可知，先走这条映射再走 h，与直接用 jnTransform 变换 h 的结果相同。'],
  ],
  '1350.12': [
    [0, '用恒等函数找出逆映射', '给定 g:B→A，jnPull 把 h:A→D 变成 h∘g。取 D=B，预合成的逆把 id_B 送到 f:A→B，jnLeft 证明 id_B=f∘g。再取 D=A，id_A 和 g∘f 预合成后的值相等，jnInject 利用 guideInject 消去预合成。'],
    [5, '把结论用到 jnUniversal', '预合成 jnUniversal 的效果已经由 jnRepLaw 与 jnTransform 比较过。jnPreIso 将后者的逆数据移给前者，再把两边的恒等函数代入，便得到 Join (Sus a) b 与 Sus (Join a b) 的等价。'],
  ],
  '1356.0': [
    [0, '数对上的路径究竟记录什么', '设 p 从数对 X 走到 Y。hpFst 取第一分量，ap (hpFst a b) p 给出底空间路径 q。第二分量所在的类型可能变了，所以 hpFibre 给出的是沿 q 传输后的等式。把这两项配成 hpEncode。'],
    [4, '从两项数据还原原路径', 'guideSigma 先构造两个显式数对之间的路径，hpDecode 在两端用 guideEta 对齐 X 和 Y。hpRound 让终点随 p 变化，归纳到 p 自反，便能检查这次还原确实保留了原路径。'],
    [6, '什么时候投影能检测非自反环', '假设数对上的环 p 投影后自反。用这条等式把编码的第一项换成自反，第二项就落到 u=u。若这里的任意两项都相等，hpLoopCodeRefl 就把整个编码与自反环的编码认作相同。经 hpDecode 还原，hpDetect 得出 p 自反。'],
  ],
  '1356.3': [
    [0, '把非自反见证送进编码空间', '把 f 对环的作用记作 hzJoinLoopMap。若 f 有左逆，环的像也能恢复原环。hzJoinLiftWitness 把环及其非自反证明一起送过去，hzJoinRaise 再把同一论证用于环空间。'],
    [3, '投影前先查纤维里还剩哪种路径', 'hzProjectLoop 取编码的第一分量。若它自反，hpDetect 需要第二分量的自环构成纯命题，才能排除原环非自反。hzLiftEncoding 先把环送到数对编码里，正是为了能应用这个判据。'],
    [6, '为什么需要编码两次', '对三重环先用 hzFirstEncoding，再把所得的二重环交给 hzSecondEncoding。此时投影需要比较的是 refl u 到自身的路径。假设 s 说明 u=u 是集合，所以 s (refl u) (refl u) 恰好给出所需的唯一性。'],
  ],
  '1356.5': [
    [0, '给数对上的环编码', '从点 (x,u) 出发，底空间中的环 p 还要满足沿 p 传输 u 后回到 u。hzMarkDecode 把这两项合成数对上的环，hzMarkRestore 证明再投影到第一分量就得到原来的 p。'],
    [9, '把二维环当成编码之间的路径', '取 r:refl x=refl x 作第一分量。第二分量要把 refl u 沿 r 传输后的值与 refl u 比较，由 u=u 的命题性给出。hzMarkLiftAt 组装这两个分量，hzMarkLift 再把这条路径送入解码函数。'],
    [11, '核对提升没有丢掉原环', 'hzLiftProjection 计算刚才那条编码路径的第一投影，结果是 r。若解码后的环自反，hzRecoverLoop 用投影等式和消去律就会推出 r 自反。hzMarkReflect 把这个推论留给后面的反证。'],
  ],
  '1356.6': [
    [0, '比较标记上的两条自环', '一个标记是 (s,p)，其中 p 给每个点选一条自环，s 说明这些自环族构成集合。由 guideSetProp，第一项也是纯命题。hzMarkPairSet 用已证的数对路径编码 guideProdCode，把比较自环化成分别比较两项的路径。'],
    [6, '把自环族提升到宇宙', '函数外延把 p 拼成恒等函数的自环。逆数据的唯一性给出 hzMarkInv，使这个环能提升到恒等等价上。再应用 ua，把基点从 ua (eqvrefl a) 换成 refl a，就得到类型 a 在宇宙中的二维环。'],
    [10, '为每个标记保存可供反证的条件', 'hzPackLift 保存一个提升后的环和一条蕴含式。若提升后的环自反，提升前的环也自反。hzMarkWithLaw 把它应用到所有带标记的点。末尾的 hzMarkPiSet 用函数外延把逐点的集合性传给整个函数类型。'],
  ],
  '1356.8': [
    [0, '先在基点取得逆数据的唯一性', '标记空间 hzMarkSpace 含有类型本身，住在 U1。这里要比较它上面的函数，前面以 a:U 为参数的引理无法直接代入。先在这个宇宙层把恒等函数的左逆和右逆分别缩到恒等，hzMarkBigBiId 再把两份唯一性配在一起。'],
    [7, '把经线计算律提高到所需的宇宙层', '要把一条经线映成类型路径，悬挂递归的目标是 U1，本身属于 U2。hzMarkTopApSus 在这一层消去 transconst。随后 hzMarkExtend 用逆数据的唯一性比较面分支的两条路径，使基点的逆数据能延伸到整个球面。'],
    [14, '让经线记录一族自等价', '把第 x 条经线映成 ua (e x)，若它等于基准经线，应用 id2eqv 就得到 e x 等于 e base2。所需的自等价由 hzMarkAction 构造，每个点 t 的二维环给出面分支，逆数据从基点的恒等函数延伸而来。'],
    [23, '在带旋转的圆周处导出矛盾', '若所有经线都相等，每个 t 在这族自等价下的像就恒等于 t，消去公共的常值面便知提升后的环自反。hzReadLift 取出随环保存的证明，推出圆周上的原环也自反，与 hzMarkCircleApart 矛盾。'],
  ],
  '1356.9': [
    [0, '先算常值函数的面像', '常值函数把每条路径送到自反，但沿 surf 比较的是两条路径的像。hzMarkConstTwo 将逐条的计算律放进自然性方块，得到面像也自反。一般函数 f 的这个面像记为 hzMarkFace。'],
    [3, '从面像自反推出函数逐点恒定', '比较 f 与常值函数 x ↦ f base2。若 f 的面像自反，两个函数在 surf 上作用相同，hzMarkBandZero 就消去了沿面的变化。以基点处的自反为起点，用球面归纳得到每个 f x 到 f base2 的路径。'],
    [6, '把见证移到北极的环空间', '取 f 为经线族，若 surf 的像自反，所有经线就都等于基准经线，与假设矛盾。hzMarkReturn 沿基准经线作路径归纳，把非自反见证从南北极之间的路径空间移到北极的环空间。'],
  ],
  '1356.11': [
    [0, '固定被旋转的点，让旋转参数变化', '记 t 对应的自等价为 hzJoinTurn t。固定 x，函数 hzJoinEval x 把 t 送到旋转后的 x。先取 x=base。rotationAtBase 用 guideSigmaFirst 投影到函数自环，hzJoinHapply 再在 base 求值，结果正是 loop。'],
    [8, '由基点推广到每个 x', 'hzJoinEval base 把 loop 送到 loop，因此圆周归纳给出它与恒等函数的同伦。沿这个同伦搬回逆数据，得到 hzJoinAtBase。现在对 x 做圆周归纳，利用逆数据的唯一性补上环分支。'],
    [12, '由南极的目标点反求经线', '两极的纤维都选 S¹。令第 t 条经线映成 ua (hzJoinTurn t)，用 guideTransportUA 算出沿它传输正好是旋转。hzJoinChoose 给出固定 x 时 t ↦ trans hzJoinFamily (merid t) x 的逆数据，因而可以从目标点 y 找回 t。'],
  ],
  '1356.12': [
    [0, '把逐点比较合成函数的传输等式', '沿 p:x=y 要比较 l:b x→d 与 r:b y→d。对每个 u，已知 l u=r (trans b p u)。把 transconst 接在前面就能用解码圆周时的 guideArrowMove。hzJoinTrace 反向读出每个 u 的比较，hzJoinTraceLaw 核对读回的正是原证据。'],
    [6, '先让终点等于传输结果', 'hpCode 中最容易处理的终点是 trans b p u，第二项可直接取自反。hzJoinReadPath 把这条数对路径的像写成 hzJoinTrace 的值。再代入经线分支的计算律，hzJoinReadBeta 就把它化为事先给定的比较。'],
    [8, '再把终点换成指定的 v', '给定 q:trans b p u=v，沿 q 作路径归纳即可把终点换成 v。hzLiftSeam 为每条经线选好要读回的比较，hzJoinLiftBeta 核对传输终点的情形，hzJoinLiftFull 再用 hzJoinReadEnd 得到指定的 h u v。'],
  ],
  '1356.13': [
    [0, '先写清楚要从哪里映到哪里', 'hzJoinJoin 是北极纤维和南极纤维的联结，hzJoinSum 是整族的总空间。hzJoinChoices 要求固定北极纤维的 x 后，经线索引到传输结果的函数有逆。前面已经为旋转构成的族准备了 hzJoinChoose。'],
    [5, '为两端的点选择一条经线', '给定 x 和 y，pr0 (pr1 (i x)) y 用右逆给出经线索引。右逆律从 y 指向传输结果，guideSigma 要求反方向，所以对它取逆。hzJoinEdge 把经线和这条等式配成总空间中的路径，jnMake 用它定义去程。'],
    [8, '总空间中的路径怎样回到原边', '北极和南极的纤维分别送到联结的左右两侧。hzJoinPath 指定从 x 到 y 的原生成边。hzJoinBackEdge 用 hzJoinLiftFull 核对沿刚选出的经线回去，得到的确实是这条边。'],
    [13, '由一条边推到整个联结', 'hzJoinForwardEdge 和 hzJoinBackEdge 分别处理两程，guideFollowEdge 把它们接成 hzJoinBeta。对数对归纳可覆盖任意边参数 w。两端的点都不动，guideEdgeUnit 补齐恒等映射一侧的方块，交给 jnExt 就得到左逆。'],
  ],
  '1356.15': [
    [0, '从三维球面的北极进入联结', '把 S² 经 jnSphere 和 guideBoolJoin 的逆换成 Join Bool S1，外层悬挂仍以北极为基点。jnUniversal 把这个北极送到联结左侧的 North Bool。预合成的逆给出左逆，hzJoinThroughNorth 因而保留非自反性。'],
    [4, '核对两次换空间后的基点', '沿等价改变联结左因子时，基点也要跟着正向函数移动。guideSuspensionCircle 把 North Bool 送到 base，所以可以使用 hzJoinOnSusp 将见证投影到圆周悬挂的北极。最后 guideRoundSuspension 将北极送到 base2，这就是 hzHopfWitness 的基点。'],
  ],
  '1582.9': [
    [0, '从左侧的像中取回元素', '若左侧输入也映到末位，单射性就会让左右标签相等，和 permApart 矛盾。凭这份证明，permTake 能从像中剥去左标签，permTakePath 保证贴回标签就得到原值。'],
    [7, '限制逆函数并验证往返', '若逆函数把左侧元素送到末位，正向函数就无法将它送回，所以也能定义 permReadInv。permInsideLaw 先贴上左标签，在大集合里应用逆律，再由左包含的单射性去掉标签，交换两个函数便得到另一条逆律。'],
  ],
};
