const cut='{a@Q|a<=1q&~a=1q}',outside='Q\\'+cut;
const union='('+outside+')U'+cut;
const strict='Vx:Vy:(x@'+cut+'>y@'+outside+'>(x<=y&~x=y))';
const greatest='Ex:(x@'+cut+'&Vy:(y@'+cut+'>x>=y))';

export function cuts(p){
    const one=()=>p.ax('bQone');
    const member=t=>p.spec(p.ax('bCutIn'),t);
    p.lemma('bCutIn','写出下集的成员条件','将筛选变量 a 全称概括，以后可把它换成任意有理数。',[],
        'Va:(a@'+cut+'<>(a@Q&(a<=1q&~a=1q)))',()=>p.all('a',()=>p.ax('d{@|}','a','Q','a<=1q&~a=1q')));
    p.lemma('bCutOut','写出补集的成员条件','差集只收入属于 Q 且没有被选进下集的点。',[],
        'Vk:(k@'+outside+'<>(k@Q&~k@'+cut+'))',()=>p.all('k',()=>{
            const def=p.use('.=r@',p.refl('k'),p.ax('d\\','Q','k',cut));
            return p.use('.<>t',def,p.ax('d{@|}','k','Q','~k@'+cut));
        }));
    p.lemma('bCutEdges','零在里面，一在外面','0q 使下集非空。若下集等于 Q，1q 也要属于下集，这会要求 1q≠1q。',
        [],'~'+cut+'={}&~'+cut+'=Q',()=>{
            const signs=p.ax('bQonePos');
            const ne=p.contra('0q=1q',h=>[p.sym(h),p.right(signs)]);
            const inside=p.back(member('0q'),p.and(p.ax('bQzero'),p.and(p.left(signs),ne)));
            const proper=p.contra(cut+'=Q',h=>{
                const edge=p.rw(p.sym(h),one());
                return [p.refl('1q'),p.right(p.right(p.to(member('1q'),edge)))];
            });
            return p.and(p.use('.=n{}',inside),proper);
        });
    p.lemma('bCutCover','补集恰好填满缺的部分','给定任意有理数 k，按它是否入选分两种情况。反向从并集的任意一支都能取出 k 属于 Q。',
        [],'('+cut+'<Q)&('+union+'=Q)',()=>{
            const all=p.all('k',()=>p.assume('k@'+cut,h=>p.left(p.to(member('k'),h))));
            const same=p.all('k',()=>{
                const diff=p.spec(p.ax('bCutOut'),'k'),both=p.ax('dU','k',outside,cut);
                const f=p.assume('k@('+union+')',h=>p.either(p.to(both,h),
                    out=>p.left(p.to(diff,out)),inside=>p.mp(p.spec(all,'k'),inside)));
                const r=p.assume('k@Q',h=>p.back(both,p.cases('k@'+cut,
                    yes=>p.step('.|2',[yes],'k@'+outside),
                    no=>p.step('.|1',[p.back(diff,p.and(h,no))],'k@'+cut))));
                return p.iff(f,r);
            });
            return p.and(p.back(p.ax('d<',cut,'k','Q'),all),p.call('.ext',['k',union,'Q'],same));
        });
    p.lemma('bCutSeparate','下集里的点严格小于外面的点','若外点 y 不大于内点 x，就有 y≤x≤1。y 若等于一，会迫使 x 也等于一。因此 y 也应该入选。',
        ['x@'+cut,'y@'+outside],'x<=y&~x=y',(inside,outsideFact)=>{
            const [a,small]=p.split(p.to(member('x'),inside),2);
            const [b,out]=p.split(p.to(p.spec(p.ax('bCutOut'),'y'),outsideFact),2);
            const reverse=p.contra('y<=x',order=>{
                const h=p.use('bQtrans',b,a,one(),order,p.left(small));
                const ne=p.contra('y=1q',eq=>[p.use('bQanti',a,one(),p.left(small),p.rw(eq,order,1)),p.right(small)]);
                return [p.back(member('y'),p.and(b,p.and(h,ne))),out];
            });
            const le=p.either(p.use('bQtotal',a,b),yes=>yes,no=>p.step('.m',[no,reverse],'x<=y'));
            return p.and(le,p.contra('x=y',eq=>[p.rw(eq,inside,1),out]));
        });
    p.lemma('bCutHigher','任何内点都能向右移动','在 x 与一之间取有理数 t。它也属于下集，却比 x 大。由此可以排除 x 是最大元。',
        ['x@'+cut],'~Vy:(y@'+cut+'>x>=y)',inside=>{
            const [a,h]=p.split(p.to(member('x'),inside),2);
            const strict=p.contra('1q<=x',back=>[p.use('bQanti',a,one(),p.left(h),back),p.right(h)]);
            const between=p.use('bQdense',a,one(),strict);
            return p.take(between,'t',data=>{
                const [t,lower,upper]=p.split(data,3);
                const le=p.either(p.use('bQtotal',t,one()),yes=>yes,no=>p.step('.m',[no,upper],'t<=1q'));
                const ne=p.contra('t=1q',eq=>[p.rw(p.sym(eq),p.use('.|i',p.use('bQtotal',one(),one())),-1),upper]);
                const point=p.back(member('t'),p.and(t,p.and(le,ne)));
                return p.contra('Vy:(y@'+cut+'>x>=y)',max=>[p.to(p.ax('d>=','x','t'),p.mp(p.spec(max,'t'),point)),lower]);
            });
        });
    return p.finish('逐项核对实数的定义','把下集的类型、非空、真包含、覆盖、严格分离和没有最大元依次填回定义。',()=>{
        const cover=p.ax('bCutCover');
        const all=p.ax('vv>>bCutSeparate','x','y');
        const noMax=p.contra(greatest,exists=>[exists,p.take(exists,'x',h=>
            p.step('.m',[p.right(h),p.use('bCutHigher',p.left(h))],'~('+greatest+')'))]);
        const info=p.and(p.ax('bCutEdges'),p.right(cover),all,noMax);
        const test=p.back(p.spec(p.ax('ddkCut'),cut),info);
        const power=p.back(p.ax('dPow',cut,'Q'),p.left(cover));
        const sep=p.spec(p.ax('vd{@|}','a','a','Pow(Q)','DdkCut(a)'),cut);
        return p.back(p.use('.=r@',p.refl(cut),p.ax('dR')),p.back(sep,p.and(power,test)));
    });
}
