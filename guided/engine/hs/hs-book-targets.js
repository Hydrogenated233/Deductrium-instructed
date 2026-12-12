// Keep the upstream map verbatim in data/hs-targets-v2.json. This entry used a
// classic inline guard twice in a formula position; HS expects guards in the
// rule signature. The proposition and the side condition both stay the same.
const boundedCollection='∃x:∀z:(#nf($0,x) → z∈x)⊢∃!x:∀z:(z∈x ↔ #nf($0,x))';
export function bookProofTargets(source){
    if(source[1732]!==boundedCollection)return source;
    return {...source,1732:'#nf($0,x),'+boundedCollection.replaceAll('#nf($0,x)','$0')};
}
