import {verifyTypeSolutions} from '../solutions/verify-type-solutions.mjs';

export const hopfReduction={
    lemmaTarget:'(Sr:refl (refl base2)=refl (refl base2),not (r=rfl))->(Sf:S3->S2,not (f=Lx:S3,base2))',
    tools:['type','ttsimplFn','ttEq','ttrfl','ttap','ttap2','ttransC','ttapd2','ttrans2','ttS2','ttindS2','ttSus','ttS3','ttProd','ttpr','ttcompeq','ttinveq','tteqprop1','ttindeq','ttelimeq','ttnotFn','ttfnext'],
    partialSections:[
        {
            title:'写出悬挂映射在经线上的计算律',
            why:'先用常值族的消去器定义悬挂映射。消去器给出的是依赖路径的计算律，消去共同的 transport 路径后，普通的 ap 恰好给出指定的经线路径。',
            commands:[
                'hopfCancelFront := La:U.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lz:a.Ls:x=z.Pw:a,Pq:z=w,Pr:z=w,s*q=s*r->q=r) (Lw:a.Lq:x=w.Lr:x=w.Lh:q=r.h) y p',
                'hopfApdValue := La:U.Lb:U.Lf:a->b.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lz:a.Lq:x=z.apd f q=(transconst q (f x))*(ap f q)) rfl y p',
                'hopfRecSus := La:U.Lb:U.Ln:b.Ls:b.Lk:a->n=s.ind_Sus (Lz:Sus a.b) n s (Lz:a.(transconst (merid z) n)*(k z))',
                'hopfApSus := La:U.Lb:U.Ln:b.Ls:b.Lk:a->n=s.Lz:a.hopfCancelFront b (trans (Lt:Sus a.b) (merid z) n) n (transconst (merid z) n) s (ap (hopfRecSus a b n s k) (merid z)) (k z) ((inveq (hopfApdValue (Sus a) b (hopfRecSus a b n s k) (North a) (South a) (merid z)))*(@apd_merid @0 @0 a (Lt:Sus a.b) n s (Lw:a.(transconst (merid w) n)*(k w)) z))'
            ]
        },
        {
            title:'用给定的三重环指定球面的面分支',
            why:'把 S² 映到 base2 的环空间，基点处取自反。面分支先放入给定三重环，再接上常值函数的面数据。把这个环族用作 S³ 的悬挂经线数据。',
            commands:[
                'hopfLoops := base2=base2',
                'hopfTriple := (refl (refl base2))=(refl (refl base2))',
                'hopfTrivialFamily := Lx:S2.refl base2',
                'hopfFlatFace := apd2 hopfTrivialFamily surf',
                'hopfMeridians := Lr:hopfTriple.ind_S2 (Lx:S2.hopfLoops) (refl base2) (r*hopfFlatFace)',
                'hopfCandidate := Lr:hopfTriple.hopfRecSus S2 S2 base2 base2 (hopfMeridians r)',
                'hopfMeridianBeta := Lr:hopfTriple.hopfApSus S2 S2 base2 base2 (hopfMeridians r)'
            ]
        },
        {
            title:'常值映射会把所有经线送到同一条路径',
            why:'假定候选映射等于常值映射。沿这个等式搬运常值映射的经线性质，再用悬挂的计算律，得到候选映射的经线数据处处等于它在 base2 处的值。函数外延把这些逐点等式拼成函数等式。',
            commands:[
                'hopfConstant := Lx:S3.base2',
                'hopfSameMeridians := Lf:S3->S2.Px:S2,ap f (merid x)=ap f (merid base2)',
                'hopfApConst := Lx:S3.Ly:S3.Lp:x=y.ind_eq x (Lz:S3.Lq:x=z.ap hopfConstant q=refl base2) rfl y p',
                'hopfConstantSame := Lx:S2.(hopfApConst (North S2) (South S2) (merid x))*(inveq (hopfApConst (North S2) (South S2) (merid base2)))',
                'hopfCollapseFamily := Lr:hopfTriple.Lp:hopfCandidate r=hopfConstant.fnext (Lx:S2.(inveq (hopfMeridianBeta r x))*(trans hopfSameMeridians (inveq p) hopfConstantSame x)*(hopfMeridianBeta r base2))'
            ]
        },
        {
            title:'消去共同的面数据，得到三重环自反',
            why:'沿经线数据的函数等式比较两边在 surf 上的作用。球面消去器把一边算成三重环接常值面数据，另一边就是常值面数据。消去共同的后段，得到三重环自反。于是任何非平凡三重环都能构造一道 1359 的解。',
            commands:[
                'hopfCancelBack := La:U.Lx:a.Ly:a.Lz:a.Lp:y=z.ind_eq y (Lt:a.Ls:y=t.Pq:x=y,Pr:x=y,q*s=r*s->q=r) (Lq:x=y.Lr:x=y.Lh:q*rfl=r*rfl.(inveq (rightrfl q))*h*(rightrfl r)) z p',
                'hopfFaceTrivial := Lg:S2->hopfLoops.(apd2 g surf)=(apd2 (Lx:S2.g base2) surf)',
                'hopfFaceCollapse := Lr:hopfTriple.Lp:hopfCandidate r=hopfConstant.(inveq (@apd_surf @0 (Lx:S2.hopfLoops) (refl base2) (r*hopfFlatFace)))*(trans hopfFaceTrivial (inveq (hopfCollapseFamily r p)) (refl hopfFlatFace))',
                'hopfForceRefl := Lr:hopfTriple.Lp:hopfCandidate r=hopfConstant.hopfCancelBack ((refl base2)=(refl base2)) (refl (refl base2)) (refl (refl base2)) ((trans2 (Lx:S2.hopfLoops) surf (refl base2))*(refl (refl base2))) hopfFlatFace r (refl (refl (refl base2))) (hopfFaceCollapse r p)',
                'hopfFromThreeLoop := Lw:(Sr:hopfTriple,not(r=rfl)).pair (Lf:S3->S2.not(f=hopfConstant)) (hopfCandidate (pr0 w)) (Lp:hopfCandidate (pr0 w)=hopfConstant.prd1 w (hopfForceRefl (pr0 w) p))',
                'hopfFromThreeLoop : (Sr:refl (refl base2)=refl (refl base2),not (r=rfl))->(Sf:S3->S2,not (f=Lx:S3,base2))'
            ]
        }
    ],
    remaining:[
        '本引理把 1359 的映射和非平凡性同时归约到 1356。它仍然要求输入一个非自反的三重环。原先的圆周纤维族没有提供这个输入。'
    ]
};

export const hopfSigmaProjection={
    lemmaTarget:'Pa:U,Pc:a->U,Px:a,Pb:c x,isSet(b=b)->(Sr:refl(refl(pair c x b))=refl(refl(pair c x b)),not(r=rfl))->(Sr:refl(refl x)=refl(refl x),not(r=rfl))',
    tools:[...new Set([...hopfReduction.tools,'ttindProd','ttisProp','ttisSet'])],
    partialSections:[
        {
            title:'把依赖数对的路径拆成底空间路径和纤维路径',
            why:'路径归纳给出两项数据。第一项是路径的第一投影，第二项比较搬运后的纤维值。把两项重新合在一起会恢复原路径。',
            commands:[
                'hpEta := La:U.Lb:a->U.ind_Prod b (Lw:(Sx:a,b x).w=pair b (pr0 w) (prd1 w)) (Lx:a.Lu:b x.rfl)',
                'hpSigma := La:U.Lb:a->U.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lt:a.Ls:x=t.Pu:b x,Pv:b t,(trans b s u=v)->(pair b x u=pair b t v)) (Lu:b x.Lv:b x.Lq:u=v.ap (Lw:b x.pair b x w) q) y p',
                'hpFst := La:U.Lb:a->U.Lx:(Sz:a,b z).pr0 x',
                'hpCode := La:U.Lb:a->U.Lx:(Sz:a,b z).Ly:(Sz:a,b z).Lp:pr0 x=pr0 y.trans b p (prd1 x)=prd1 y',
                'hpFibre := La:U.Lb:a->U.Lx:(Sz:a,b z).Ly:(Sz:a,b z).Lp:x=y.ind_eq x (Lt:(Sz:a,b z).Lq:x=t.hpCode a b x t (ap (hpFst a b) q)) rfl y p',
                'hpEncode := La:U.Lb:a->U.Lx:(Sz:a,b z).Ly:(Sz:a,b z).Lp:x=y.pair (hpCode a b x y) (ap (hpFst a b) p) (hpFibre a b x y p)',
                'hpDecode := La:U.Lb:a->U.Lx:(Sz:a,b z).Ly:(Sz:a,b z).Lq:(Sp:pr0 x=pr0 y,hpCode a b x y p).(hpEta a b x)*(hpSigma a b (pr0 x) (pr0 y) (pr0 q) (prd1 x) (prd1 y) (prd1 q))*(inveq (hpEta a b y))',
                'hpRound := La:U.Lb:a->U.Lx:a.Lu:b x.Ly:(Sz:a,b z).Lp:(pair b x u)=y.ind_eq (pair b x u) (Lt:(Sz:a,b z).Lq:(pair b x u)=t.hpDecode a b (pair b x u) t (hpEncode a b (pair b x u) t q)=q) rfl y p',
                'hpDetect := La:U.Lb:a->U.Lx:a.Lu:b x.Lh:isProp ((trans b (refl x) u)=u).Lp:(pair b x u)=(pair b x u).Lq:(ap (hpFst a b) p)=(refl x).(inveq (hpRound a b x u (pair b x u) p))*(ap (hpDecode a b (pair b x u) (pair b x u)) (hpSigma (x=x) (hpCode a b (pair b x u) (pair b x u)) (ap (hpFst a b) p) (refl x) q (hpFibre a b (pair b x u) (pair b x u) p) (refl u) (h (trans (hpCode a b (pair b x u) (pair b x u)) q (hpFibre a b (pair b x u) (pair b x u) p)) (refl u))))'
            ]
        },
        {
            title:'路径函数有左逆时，升高一层仍可恢复输入',
            why:'对路径作归纳证明复合映射对路径的作用。一个函数若有逐点左逆，取它的路径作用后仍可以恢复原路径，恢复时要用左逆律调整两个端点。',
            commands:[
                'hpApComp := La:U.Lb:U.Lc:U.Lf:a->b.Lg:b->c.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lz:a.Lq:x=z.ap g (ap f q)=ap (Lt:a.g(f t)) q) rfl y p',
                'hpLiftBack := La:U.Lb:U.Lf:a->b.Lg:b->a.Lh:Px:a,g(f x)=x.Lx:a.Ly:a.Lp:f x=f y.(inveq(h x))*(ap g p)*(h y)',
                'hpLiftRound := La:U.Lb:U.Lf:a->b.Lg:b->a.Lh:Px:a,g(f x)=x.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lz:a.Lq:x=z.hpLiftBack a b f g h x z (ap f q)=q) ((ap (Lk:x=g(f x).k*(h x)) (rightrfl (inveq (h x))))*(leftinveq (h x))) y p',
                'hpLiftInj := La:U.Lb:U.Lf:a->b.Lg:b->a.Lh:Px:a,g(f x)=x.Lx:a.Ly:a.Lp:x=y.Lq:x=y.Ls:ap f p=ap f q.(inveq (hpLiftRound a b f g h x y p))*(ap (hpLiftBack a b f g h x y) s)*(hpLiftRound a b f g h x y q)',
                'hpNatural := La:U.Lb:U.Lf:a->b.Lg:a->b.Lh:Px:a,f x=g x.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lz:a.Ls:x=z,((ap f s)*(h z))=((h x)*(ap g s))) (inveq (rightrfl (h x))) y p',
                'hpPropCenter := La:U.Lh:isProp a.Lx:a.Ly:a.Lp:x=y.ind_eq x (Lz:a.Lq:x=z.(inveq(h x x))*(h x z)=q) (leftinveq(h x x)) y p',
                'hpPropSet := La:U.Lh:isProp a.Lx:a.Ly:a.Lp:x=y.Lq:x=y.(inveq (hpPropCenter a h x y p))*(hpPropCenter a h x y q)'
            ]
        }
    ],
    remaining:['对 Hopf 类型族，基点纤维是 S1。圆周环与整数的等价可给出 isSet(base=base)。还须在总空间的基点处提交一个不等于自反的三重环。']
};
const sigmaContext='La:U.Lb:a->U.Lx:a.Lu:b x.';
const sigmaArgs='a b x u';
const point='(hpPoint '+sigmaArgs+')';
const loops='(hpLoops '+sigmaArgs+')';
const omegaTwo='(hpOmegaTwo '+sigmaArgs+')';
const baseCode='(hpBaseCode '+sigmaArgs+')';
const sigmaCode='(hpSigmaCode '+sigmaArgs+')';
const codePoint='(hpCodePoint '+sigmaArgs+')';
const codeLoops='(hpCodeLoops '+sigmaArgs+')';
const upperCode='(hpUpperCode '+sigmaArgs+')';
const upperSigma='(hpUpperSigma '+sigmaArgs+')';
const encode='(hpEncodeLoop '+sigmaArgs+')';
const raised='(hpRaised '+sigmaArgs+')';
const encodeUpper='(hpEncodeUpper '+sigmaArgs+')';
const compose='(hpComposite '+sigmaArgs+')';
const projected='(hpSecond a b x u)';
const refl2='(refl (refl '+point+'))';
const reflexiveCode='(refl '+codePoint+')';
const third='Lr:'+refl2+'='+refl2+'.';
const projEq='Lh:ap '+projected+' r=refl (refl (refl x)).';
const define=(n,p)=>n+' := '+sigmaContext+p;

hopfSigmaProjection.partialSections.push({
    title:'在两层环空间上重用数对的路径分解',
    why:'第一次拆解普通环，第二次拆解拆解后的环之间的路径。这样三重环成了依赖数对之间的普通路径，投影与直接逐层作用 ap 一致。',
    commands:[
        define('hpPoint','pair b x u'),
        define('hpLoops',point+'='+point),
        define('hpOmegaTwo','(refl '+point+')=(refl '+point+')'),
        define('hpBaseCode','hpCode a b '+point+' '+point),
        define('hpSigmaCode','Sp:x=x,'+baseCode+' p'),
        define('hpCodePoint','pair '+baseCode+' (refl x) (refl u)'),
        define('hpCodeLoops',codePoint+'='+codePoint),
        define('hpUpperCode','hpCode (x=x) '+baseCode+' '+codePoint+' '+codePoint),
        define('hpUpperSigma','Sp:(refl x)=(refl x),'+upperCode+' p'),
        define('hpEncodeLoop','hpEncode a b '+point+' '+point),
        define('hpRaised','Lp:'+omegaTwo+'.ap '+encode+' p'),
        define('hpEncodeUpper','hpEncode (x=x) '+baseCode+' '+codePoint+' '+codePoint),
        define('hpSecond','Lp:'+omegaTwo+'.ap (Lp:'+loops+'.ap (hpFst a b) p) p')
    ]
});

const baseLoops='(x=x)';
const outTwo='((refl x)=(refl x))';
const projectCode='(hpFst '+baseLoops+' '+baseCode+')';
const projectUpper='(hpFst '+outTwo+' '+upperCode+')';
const decoderOne='(hpDecode a b '+point+' '+point+')';
const roundOne='(hpRound a b x u '+point+')';
const recover='hpLiftBack '+loops+' '+sigmaCode+' '+encode+' '+decoderOne+' '+roundOne+' (refl '+point+') (refl '+point+')';
const recoverLaw=recover.replace('hpLiftBack','hpLiftRound');
hopfSigmaProjection.partialSections.push({
    title:'纤维环空间是集合时，投影不会杀死三重环',
    why:'假定三重环投影成自反。拆到第二层以后，比较的是两个依赖数对之间的路径。它的底空间路径已知自反，剩下的纤维路径坐落在命题中，故也能恢复成自反。逐层用左逆律把这个结果搬回原三重环。',
    commands:[
        define('hpComposite','Lp:'+omegaTwo+'.ap '+projectCode+' ('+raised+' p)'),
        define('hpCompositeLaw','Lp:'+omegaTwo+'.hpApComp '+loops+' '+sigmaCode+' '+baseLoops+' '+encode+' '+projectCode+' (refl '+point+') (refl '+point+') p'),
        define('hpCompare',third+projEq+'(inveq (rightrfl (ap '+compose+' r)))*(hpNatural '+omegaTwo+' '+outTwo+' '+compose+' '+projected+' (hpCompositeLaw '+sigmaArgs+') '+refl2+' '+refl2+' r)*h'),
        define('hpProjectionLaw',third+'(hpApComp '+codeLoops+' '+upperSigma+' '+outTwo+' '+encodeUpper+' '+projectUpper+' '+reflexiveCode+' '+reflexiveCode+' (ap '+raised+' r))*(hpApComp '+omegaTwo+' '+codeLoops+' '+outTwo+' '+raised+' (Lq:'+codeLoops+'.ap '+projectCode+' q) '+refl2+' '+refl2+' r)'),
        define('hpProofUp','Ls:isSet(u=u).'+third+projEq+'hpDetect '+outTwo+' '+upperCode+' (refl (refl x)) (refl (refl u)) (hpPropSet ((refl u)=(refl u)) (s (refl u) (refl u)) (refl(refl u)) (refl(refl u))) (ap '+encodeUpper+' (ap '+raised+' r)) ((hpProjectionLaw '+sigmaArgs+' r)*(hpCompare '+sigmaArgs+' r h))'),
        define('hpProofMiddle','Ls:isSet(u=u).'+third+projEq+'hpLiftInj '+codeLoops+' '+upperSigma+' '+encodeUpper+' (hpDecode '+baseLoops+' '+baseCode+' '+codePoint+' '+codePoint+') (hpRound '+baseLoops+' '+baseCode+' (refl x) (refl u) '+codePoint+') '+reflexiveCode+' '+reflexiveCode+' (ap '+raised+' r) (refl '+reflexiveCode+') (hpProofUp '+sigmaArgs+' s r h)'),
        define('hpProofDown','Ls:isSet(u=u).'+third+projEq+'hpLiftInj '+omegaTwo+' '+codeLoops+' '+raised+' ('+recover+') ('+recoverLaw+') '+refl2+' '+refl2+' r (refl '+refl2+') (hpProofMiddle '+sigmaArgs+' s r h)'),
        define('hpProjectNontrivial','Ls:isSet(u=u).Lw:(Sr:'+refl2+'='+refl2+',not(r=rfl)).pair (Lr:(refl (refl x))=(refl (refl x)).not(r=rfl)) (ap '+projected+' (pr0 w)) (Lh:ap '+projected+' (pr0 w)=refl (refl (refl x)).prd1 w (hpProofDown '+sigmaArgs+' s (pr0 w) h))'),
        'hpProjectNontrivial : '+hopfSigmaProjection.lemmaTarget
    ]
});

if(process.argv[1]?.endsWith('classic-hopf.mjs')&&process.argv.includes('--verify')){
    const lemmas=[[1356,hopfSigmaProjection],[1359,hopfReduction]];
    const entries=Object.fromEntries(lemmas.map(([line,e])=>[line,{tools:e.tools,sections:e.partialSections}]));
    const lemmaTargets=new Map(lemmas.map(([line,e])=>[line,e.lemmaTarget]));
    const errors=await verifyTypeSolutions(entries,{
        lemmaTargets,
        report:(line,error)=>console.log(error?'FAIL '+line+' '+error:'PASS '+line)
    });
    if(Object.keys(errors).length) process.exitCode=1;
}
