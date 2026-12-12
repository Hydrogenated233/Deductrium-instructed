export function experiment(q) {
  if(q?.sourceLine===790) return 'apn5';
  if(q?.sourceLine===794) return 'asep';
  if(q?.sourceLine===1410 || q?.id==='ttNoFnext') return 'extensionality';
  return '';
}


// A restricted funext proof starts with ordinary type formers, identity
// elimination, equivalences and the single permitted construction principle.
const introTT = 'type ttsimplFn ttactic1 ttEq ttNat ttBool ttindTrue ttindFalse ttindBool ttindnat ttrfl ttProd ttSum ttindProd ttindSum ttpr ttacticLR ttacticEx tthyp ttindeq ttelimeq ttelimcond ttapply2 ttinveq ttcompeq ttlazy ttadd ttdbl ttpred ttsimplEq ttsimpl ttdestruct ttrw ttap ttnotFn';
const paths = 'ttap2 ttacticeq tteqv tteqprop1 ttransC ttransleft ttransright ttransleftright ttranseq';
const commonRouteTools=(introTT+' '+paths+' ttisProp ttisContr ttisSet ttLiftU').split(' ');
export function extensionalityTools(route){
    return new Set([...commonRouteTools,route==='I'?'ttI':'ttua']);
}
