import {rationalEmbedding} from './additive.mjs';
import {rootExistence} from './roots.mjs';

// Register rational arithmetic through order, sums, density, bounds,
// differences and grid, and the product cut (bProdCut and its prerequisites).
// rootTwo needs dQ2R, dRn, dR<=, dR* and dsqrt after the existence proof.
export function embeddedLiterals(p){
    if(p.fs.deductions.bQ2RTwo)return;
    p.lemma('bRootTwoQ','用分数表示二','整数 +2 作分子，+1 作非零分母，得到有理数 2q。',
        [],'2q@Q',()=>p.rw(p.sym(p.ax('dQ2')),p.use('bQin',p.ax('.+2@Z'),p.ax('bDenOne'))));
    for(const [digit,name,member] of [[0,'Zero','bQzero'],[1,'One','bQone'],[2,'Two','bRootTwoQ']]){
        const q=digit+'q',r=digit+'r';
        p.lemma('bQ2R'+name,`把 ${q} 嵌入实数得到 ${r}`,
            `两个下集都恰好收入严格小于 ${q} 的有理数。把嵌入定义中的筛选变量 a 改名为 x，就能对上 ${r} 的定义。`,
            [],`Q2R(${q})=${r}`,()=>{
                const cut=p.mp(p.spec(p.ax('dQ2R'),q),p.ax(member));
                const rename=p.ax('.{@|}cn','a','x','Q',`a<=${q}&~a=${q}`);
                return p.trans(cut,rename,p.sym(p.ax('dR'+digit)));
            });
    }
}

export function rootTwo(p){
    if(p.fs.deductions.bRootTwoSq)return;
    rootExistence(p);
    rationalEmbedding(p);
    embeddedLiterals(p);
    p.lemma('bRootSquareAll','把平方根分割的性质写成公式',
        '非负实数 u 的平方根分割已证明属于 R，且非负、平方等于 u。用平方根定义把三处结论中的分割都换成 sqrt(u)。',
        [],'Vu:(u@R>0r<=u>(sqrt(u)@R&0r<=sqrt(u)&sqrt(u)*sqrt(u)=u))',()=>
            p.all('u',()=>p.assume('u@R',r=>p.assume('0r<=u',le=>{
                const def=p.call('dsqrt',['u'],r,p.back(p.ax('d>=','u','0r'),le));
                return p.rw(p.sym(def),p.use('bRootSquare',r,le));
            }))));
    p.lemma('bRootTwoNonnegQ','检查有理数二的符号',
        '分母 +1 为正，只需检查分子 +2 非负。它由自然数 2 和 0 组成，故不小于整数零。',
        [],'0q<=2q',()=>{
            const rep=p.and(p.ax('.+2@Z'),p.ax('bOrdUnit'),p.sym(p.ax('dQ2')));
            const sign=p.rw(p.sym(p.ax('dZ2')),p.use('bBoundNN',p.ax('.2@N')));
            return p.back(p.left(p.use('bOrdSigns',rep)),sign);
        });
    p.lemma('bRootTwoBase','二是非负实数',
        '先用嵌入证明 2r 属于 R。每个负有理数 k 都小于 2q，否则由 0q≤2q≤k 得到矛盾。故零分割包含在 2r 中。',
        [],'2r@R&0r<=2r',()=>{
            const q=p.ax('bRootTwoQ'),image=p.ax('bQ2RTwo'),r=p.rw(image,p.use('bQ2R',q));
            const cut=p.trans(p.sym(image),p.mp(p.spec(p.ax('dQ2R'),'2q'),q));
            const all=p.all('k',()=>p.assume('k@Q',k=>p.assume('~0q<=k',neg=>{
                const lt=p.contra('2q<=k',le=>[p.use('bQtrans',p.ax('bQzero'),q,k,p.ax('bRootTwoNonnegQ'),le),neg]);
                const def=p.mp(p.spec(p.ax('bRayIn'),'2q','k'),q);
                return p.rw(p.sym(cut),p.back(def,p.and(k,lt)));
            })));
            const order=p.mp(p.spec(p.ax('v>bRootNonneg','u'),'2r'),r);
            return p.and(r,p.back(order,all));
        });
    p.lemma('bRootTwoFacts','在平方根公式中取二',
        '把 2r 属于 R 和 0r≤2r 分别代入公式，得到 √2 的类型、符号和平方。',
        [],'sqrt(2r)@R&0r<=sqrt(2r)&sqrt(2r)*sqrt(2r)=2r',()=>{
            const base=p.ax('bRootTwoBase');
            return p.mp(p.spec(p.ax('bRootSquareAll'),'2r'),p.left(base),p.right(base));
        });
    p.lemma('bRootTwo','√2 是实数','以后计算 b√2 时，用这一项核对第二个因子属于 R。',
        [],'sqrt(2r)@R',()=>p.left(p.left(p.ax('bRootTwoFacts'))));
    p.lemma('bRootTwoSqReal','√2 的平方等于实数二','从平方根公式取出等式，供实数乘法展开时合并两个 √2。',
        [],'sqrt(2r)*sqrt(2r)=2r',()=>p.right(p.ax('bRootTwoFacts')));
    p.lemma('bRootTwoSq','把 √2 的平方写成有理数的像','用 2r=Q2R(2q) 改写右端，便于把乘积的常数项合并到有理数系数里。',
        [],'sqrt(2r)*sqrt(2r)=Q2R(2q)',()=>p.trans(p.ax('bRootTwoSqReal'),p.sym(p.ax('bQ2RTwo'))));
}
