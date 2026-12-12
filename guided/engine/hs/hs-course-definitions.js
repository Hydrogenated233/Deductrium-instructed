// Both definitions have a reward in the current set-theory course. Their
// signatures come from the classic symbol definitions; check-hs-boundaries
// compares their syntax trees with the originals.
const definitions={
    dEquiv:'∀a:∀b:(Equiv(a,b)↔∃r:((∀x:(x∈a→∃!y:(y∈b∧Rel(x,r,y))))∧∀y:(y∈b→∃!x:(x∈a∧Rel(x,r,y)))))',
    dWOrder:'∀x:∀r:(WellOrder(x,r)↔(Order(x,r)∧∀s:((s⊂x∧¬s={})→∃m:(m∈s∧∀n:(n∈s→Rel(m,r,n))))))'
};
export function courseDefinitionRules(owns){
    return Object.entries(definitions).filter(([id])=>id==='dWOrder'?owns('dOrder'):owns(id))
        .map(([id,formula])=>id+':ax:⊢'+formula+';').join('\n');
}
