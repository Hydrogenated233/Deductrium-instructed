// Form the range of finite successor chains starting at ω. A chain need not
// have an upper bound or even be a function. Its backwards condition and
// induction already force all entries at any fixed natural index to agree.
export function successorSet(p){
 const {step:s,scope,spec,mp,logic:L,eliminate:use,exists:E,statement}=p;
 const cond=(c,f)=>scope('cond',c,f),all=(x,f)=>scope('var',x,f);
 const left=h=>s('./\\1',h),right=h=>s('./\\2',h),and=(a,b)=>s('./\\',a,b);
 const from=(d,h)=>s('<<.<>1',d,h),to=(d,h)=>s('<<.<>2',d,h);
 const change=(h,form,fact)=>mp(s('<a8',h,form,'#'),fact);
 const reverse=h=>s('.=s',h),coordinate=(i,a,b,c,d,e)=>mp(s('.setPair'+i,a,b,c,d),e);
 const pair=(i,t)=>'('+i+','+t+')',belongs=(i,t,r)=>pair(i,t)+'∈('+r+')';
 const nat=i=>i+'∈ℕ',S=i=>'S('+i+')',next=t=>'('+t+')∪{'+t+'}';
 const g='#g',j='#j',z='#z',q='#q',r='#chain';
 const previous=(R,k,v)=>'∃'+q+':('+belongs(k,q,R)+'∧'+v+'=('+next(q)+'))';
 const good=R=>'(∀'+g+':('+belongs('0',g,R)+'→'+g+'=ω))∧'+
  '(∀'+j+':∀'+z+':(('+nat(j)+'∧'+belongs(S(j),z,R)+')→'+previous(R,j,z)+'))';
 const H=(i,v)=>'∃'+r+':(('+good(r)+')∧'+belongs(i,v,r)+')';
 const n='#index',v='#value',c='#candidate';
 const result=(i,t)=>'('+H(i,t)+')∧∀'+c+':(('+H(i,c)+')→'+c+'='+t+')';
 const P=i=>'∃'+v+':('+result(i,v)+')';
 const record=(R,i,t,proof,fact)=>E(r,'('+good(r)+')∧'+belongs(i,t,r),R,and(proof,fact));
 function choose(ex,w,goal,f){
  if(p.hs.getP(String(ex)).from.type==='c')ex=mp(s('.i','('+statement(ex)+')'),ex);
  const renamed=s('mcnt',ex,'{'+w+'}'),body=p.hs.getP(String(renamed)).ast.nodes[1].toString();
  return use(renamed,w,body,goal,f);
 }
 const R0='{(0,ω)}';
 const atZero=all(g,()=>cond(belongs('0',g,R0),h=>coordinate(2,'0',g,'0','ω',from(s('d{.}',pair('0',g),'(0,ω)'),h))));
 const noSuccessor=all(j,()=>all(z,()=>cond(nat(j)+'∧'+belongs(S(j),z,R0),h=>{
  const impossible=coordinate(1,S(j),z,'0','ω',from(s('d{.}',pair(S(j),z),'(0,ω)'),right(h)));
  return L(previous(R0,j,z),impossible,spec(s('apn3'),j));
 })));
 const start=record(R0,'0','ω',and(atZero,noSuccessor),to(s('d{.}','(0,ω)','(0,ω)'),s('a7','(0,ω)')));
 const baseUnique=all(c,()=>cond(H('0',c),h=>choose(h,'#initial',c+'=ω',k=>mp(spec(left(left(k)),c),right(k)))));
 const base=E(v,result('0',v),'ω',and(start,baseUnique));
 function extend(i,t,hi,natural){
  const goal=H(S(i),next(t)),old='#old',newpair=pair(S(i),next(t)),one='{'+newpair+'}',R=old+'∪'+one;
  return choose(hi,old,goal,before=>{
   const ok=left(before),oldValue=right(before);
   const union=(k,y)=>s('d\\u',pair(k,y),old,one);
   const extra=(k,y,h)=>from(s('d{.}',pair(k,y),newpair),h);
   const zero=all(g,()=>cond(belongs('0',g,R),h=>{
    const choices=from(union('0',g),h),oldRule=spec(left(ok),g);
    const bad=cond(belongs('0',g,one),m=>reverse(coordinate(1,'0',g,S(i),next(t),extra('0',g,m))));
    return L(g+'=ω',choices,oldRule,bad,spec(s('apn3'),i));
   }));
   const prev=all(j,()=>all(z,()=>cond(nat(j)+'∧'+belongs(S(j),z,R),h=>{
    const target=previous(R,j,z),choices=from(union(S(j),z),right(h));
    const existing=cond(belongs(S(j),z,old),m=>{
     const prior=mp(spec(right(ok),j,z),and(left(h),m));
     return choose(prior,'#earlier',target,f=>{
      const member=L(belongs(j,'#earlier',R),left(f),union(j,'#earlier'));
      return E(q,belongs(j,q,R)+'∧'+z+'=('+next(q)+')','#earlier',and(member,right(f)));
     });
    });
    const latest=cond(belongs(S(j),z,one),m=>{
     const both=extra(S(j),z,m),k=mp(spec(s('apn4'),j,i),coordinate(1,S(j),z,S(i),next(t),both));
     const lift=L(belongs(i,t,R),oldValue,union(i,t));
     return E(q,belongs(j,q,R)+'∧'+z+'=('+next(q)+')',t,
      and(change(reverse(k),belongs('#',t,R),lift),coordinate(2,S(j),z,S(i),next(t),both)));
    });
    return L(target,choices,existing,latest);
   })));
   const inserted=to(s('d{.}',newpair,newpair),s('a7',newpair));
   return record(R,S(i),next(t),and(zero,prev),L(belongs(S(i),next(t),R),union(S(i),next(t)),inserted));
  });
 }
 const induction=all(n,()=>cond(nat(n),nn=>cond(P(n),ih=>choose(ih,v,P(S(n)),facts=>{
  const prior=left(facts),unique=right(facts),built=extend(n,v,prior,nn);
  const forced=all(c,()=>cond(H(S(n),c),other=>choose(other,'#other',c+'=('+next(v)+')',f=>{
   const ok=left(f),prev=mp(spec(right(ok),n,c),and(nn,right(f)));
   return choose(prev,'#prev',c+'=('+next(v)+')',j=>{
    const old=record('#other',n,'#prev',ok,left(j)),equal=mp(spec(unique,'#prev'),old);
    return change(equal,c+'=('+next('#')+')',right(j));
   });
  })));
  return E(v,result(S(n),v),next(v),and(built,forced));
 }))));
 const values=mp(mp(s('apn5',P(n),n),base),induction);
 const zed='#image',index='#i',out='#v',guard=(i,k)=>nat(i)+'∧('+H(i,k)+')';
 const singletonValue=all(index,()=>{
  const uniquefor=t=>'∀'+out+':(('+guard(index,out)+')→'+out+'='+t+')';
  const want='∃'+zed+':'+uniquefor(zed);
  const inside=cond(nat(index),nn=>choose(mp(spec(values,index),nn),v,want,h=>{
   const proof=all(out,()=>cond(guard(index,out),pair=>mp(spec(right(h),out),right(pair))));
   return E(zed,uniquefor(zed),v,proof);
  }));
  const outside=cond('¬'+nat(index),no=>{
   const proof=all(out,()=>L('('+guard(index,out)+')→'+out+'={}',no));
   return E(zed,uniquefor(zed),'{}',proof);
  });
  return L(want,inside,outside);
 });
 const image=spec(mp(s('arepl',index,zed,out,guard(index,out)),singletonValue),'ℕ');
 const goal='∃x:(ω∈x∧∀y:(y∈x→y∪{y}∈x))',C='#tower';
 choose(image,C,goal,h=>{
  const values=(i,t)=>nat(i)+'∧('+guard(i,t)+')';
  const first=to(spec(h,'ω'),E(index,values(index,'ω'),'0',and(s('apn1'),and(s('apn1'),start))));
  const step=all('y',()=>cond('y∈'+C,input=>{
   const ex=from(spec(h,'y'),input),future=next('y')+'∈'+C;
   return choose(ex,n,future,recorded=>{
    const nn=left(recorded),sn=mp(spec(s('apn2'),n),nn),current=right(right(recorded));
    const built=extend(n,'y',current,nn);
    return to(spec(h,next('y')),E(index,values(index,next('y')),S(n),and(sn,and(sn,built))));
   });
  }));
  return E('x','ω∈x∧∀y:(y∈x→y∪{y}∈x)',C,and(first,step));
 });
}
