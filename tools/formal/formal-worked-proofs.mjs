import {HilbertSystem} from '../../guided/engine/v2/hs/core/core.js';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';
import {successorSet} from './formal-successor-set.mjs';
const parser=new HSParser();
export function proof(rules){
 const hs=new HilbertSystem(),cmds=[];hs.rules=new Map(rules);
 function step(name,...args){
   const text=[name,...args].join(' ');
   try{hs.fromCmd([parser.parse(text,'cmd')]);}
   catch(e){if(process.env.GUIDE_DEBUG)console.error(text,e.cause?.cause?.expected?.toString(),e.cause?.cause?.actual?.toString());throw e;}
   cmds.push(text);
   return hs.getP('-1')?.id;
 }
 function statement(id){const p=hs.getP(String(id));return hs.ref_addCaptureScopeToAST(p.ast,hs.captureScope(hs.activeProp,p)).toString();}
 function logic(goal,...refs){
   let h=step('mcpt',[...refs.map(statement),goal].map(x=>'('+x+')').join('→'));
   for(const ref of refs)h=step('mp',h,ref);return h;
 }
 function scope(cmd,value,work){
   const prev=hs.activeProp?.id??0,h=step(cmd,value);const conclusion=work(h);step('cd',prev);return conclusion;
 }
 function spec(p,...ts){for(const t of ts)p=step('<a4',p,t);return p;}
 const mp=(x,y)=>step('mp',x,y);
 function exists(x,P,t,p){return mp(step('.setEi','('+P+')',x,t),p);}
 function eliminate(ex,x,P,Q,work){const a=scope('var',x,()=>scope('cond',P,work));return step('.setEe',a,ex);}
 return {cmds,step,statement,logic,scope,spec,mp,exists,eliminate,hs};
}
export function derive(n,source,inputs){
 const p=proof(source.rules),{step:s,logic:L,spec,mp,exists:E,eliminate:use,scope}=p;
 const cond=(x,f)=>scope('cond',x,f),all=(x,f)=>scope('var',x,f);
 const eq=(x,y,c,pr)=>mp(s('<a8',x,c,'#'),pr);
 const ext=(A,B,f)=>{
  const t='#member';
  const g=all(t,()=>f(t)),ax=s('mcnt',s('aext'),'{#extX,#extY,#member}');
  return mp(spec(ax,A,B),g);
 };
 const pair=(t,a,b)=>s('d{..}',t,a,b);
 const sing=(t,a)=>s('d{.}',t,a);
 const sub=(a,b,t)=>s('d\\c',a,b,t);
 const and=(a,b)=>s('./\\',a,b);
 const left=h=>s('./\\1',h),right=h=>s('./\\2',h);
 const same=(a,b)=>s('.<>',a,b);
 const change=(h,template,fact)=>eq(h,0,template,fact);
 const call=(name,args,...facts)=>facts.reduce(mp,s(name,...args));
 const tr=(a,b,start)=>change(b,'('+start+')=#',a);
 const swap=(a,b)=>ext('{'+a+','+b+'}','{'+b+','+a+'}',t=>L(t+'∈{'+a+','+b+'}↔'+t+'∈{'+b+','+a+'}',pair(t,a,b),pair(t,b,a)));
 const from=(iff,h)=>s('<<.<>1',iff,h),to=(iff,h)=>s('<<.<>2',iff,h);
 const sepMember=(t,q,a,P)=>spec(all(q,()=>s('dsep',q,a,P)),t);
 function difference(t,a,b){
  const q='#test',defined=s('d\\\\',a,b,q);
  const members=sepMember(t,q,a,'¬'+q+'∈('+b+')');
  return change(s('.=s',defined),'('+t+'∈#)↔(('+t+'∈('+a+'))∧¬('+t+'∈('+b+')))',members);
 }
 function empty(){
  const e=spec(s('asep','x','y','z','¬z=z'),'u');
  return use(e,'y','∀z:(z∈y↔z∈u∧¬z=z)','∃y:∀z:¬z∈y',a=>E('y','∀z:¬z∈y','y',all('z',()=>L('¬z∈y',spec(a,'z'),s('a7','z')))));
 }
 function bounded(mother,z,t,P,cover){
  const d='∀'+t+':('+t+'∈'+z+'↔'+P+')',selection='∀'+t+':('+t+'∈'+z+'↔'+t+'∈'+mother+'∧('+P+'))';
  const e=spec(s('asep','#container',z,t,P),mother);
  return use(e,z,selection,'∃'+z+':'+d,h=>{
   const full=all(t,()=>L(t+'∈'+z+'↔('+P+')',spec(h,t),cover()));
   return E(z,d,z,full);
  });
 }
 function onlySet(z,t,P,e){
  const C=v=>'∀'+t+':('+t+'∈'+v+'↔('+P+'))',other='#other';
  const unique=all(z,()=>all(other,()=>cond('('+C(z)+')∧('+C(other)+')',h=>
    ext(z,other,v=>L(v+'∈'+z+'↔'+v+'∈'+other,spec(left(h),v),spec(right(h),v))))));
  return to(s('BookUnique',z,C(z),other),and(e,unique));
 }
 const productRows=(a,b)=>'{{(#i,#j)|#j∈'+b+'}|#i∈'+a+'}';
 function asPair(t,a,b,entry,target,f){
  const rows=productRows(a,b),row='{(#i,#j)|#j∈'+b+'}';
  const outer=from(s('dunion',t,rows,'#u'),entry);
  return use(outer,'#u',t+'∈#u∧#u∈'+rows,target,hu=>{
   const member=left(hu),inRows=from(s('drepl','#u',row,'#i',a),right(hu));
   return use(inRows,'#i','#i∈'+a+'∧'+row+'=#u',target,hi=>{
    const inRow=change(s('.=s',right(hi)),t+'∈#',member);
    const existsJ=from(s('drepl',t,'(#i,#j)','#j',b),inRow);
    return use(existsJ,'#j','#j∈'+b+'∧(#i,#j)='+t,target,hj=>f(left(hi),left(hj),right(hj)));
   });
  });
 }
 const nt=(op,x,y,nx,ny)=>call(op==='+'?'.+@N':'.*@N',[x,y],nx,ny);
 const le=(x,y,nx,ny)=>mp(mp(spec(s('mcnt',s('d<='),'{#left,#right,#d}'),x,y),nx),ny);
 const diffBody=(x,y)=>'#d∈ℕ∧(('+x+')+#d)=('+y+')';
 function mulMonotone(x,y,z,nx,ny,nz,h){
  const a='('+x+')*('+z+')',b='('+y+')*('+z+')',result='('+a+')≤('+b+')';
  return use(from(le(x,y,nx,ny),h),'#d',diffBody(x,y),result,d=>{
   const nd=left(d),xd=right(d),product='#d*('+z+')';
   const dist=call('.+*d',[x,'#d',z],nx,nd,nz);
   const eq=change(xd,'(('+a+')+('+product+'))=#*('+z+')',s('.=s',dist));
   const ndp=nt('*','#d',z,nd,nz);
   return to(le(a,b,nt('*',x,z,nx,nz),nt('*',y,z,ny,nz)),E('#d',diffBody(a,b),product,and(ndp,eq)));
  });
 }
 const cart='ℕ×ℕ',duo=(u,v)=>'('+u+','+v+')',Z=(u,v)=>'Z('+duo(u,v)+')';
 function memberOfClass(a,b,na,nb,u,v,nu,nv){
  const ab=duo(a,b),uv=duo(u,v);
  const inAB=s('.Xi',na,nb),inUV=s('.Xi',nu,nv);
  let def=mp(spec(s('dfZ'),ab),inAB);
  const predicate='pr1('+ab+')+pr2(y)=pr2('+ab+')+pr1(y)';
  let iff=sepMember(uv,'y',cart,predicate);
  iff=change(s('.=s',def),'('+uv+'∈#)↔('+uv+'∈('+cart+')∧(pr1('+ab+')+pr2('+uv+')=pr2('+ab+')+pr1('+uv+')))',iff);
  const m=uv+'∈'+Z(a,b);
  let h=L('('+m+')↔(pr1('+ab+')+pr2('+uv+')=pr2('+ab+')+pr1('+uv+'))',iff,inUV);
  const slots=['pr1('+ab+')','pr2('+uv+')','pr2('+ab+')','pr1('+uv+')'];
  for(const [i,rule,args,dst] of [[0,'.Pr1',[a,b],a],[1,'.Pr2',[u,v],v],[2,'.Pr2',[a,b],b],[3,'.Pr1',[u,v],u]]){
   slots[i]='#';h=change(s(rule,...args),'('+m+')↔(('+slots[0]+')+('+slots[1]+')=('+slots[2]+')+('+slots[3]+'))',h);slots[i]=dst;
  }
  return h;
 }
 function balanced(a,b,c,d,na,nb,nc,nd){
  const add=(i,j)=>'('+i+')+('+j+')';
  const z=Z(a,b),w=Z(c,d),target=add(a,d)+'='+add(b,c);
  const forward=cond(z+'='+w,h=>{
   const self=to(memberOfClass(c,d,nc,nd,c,d,nc,nd),call('.+s',[c,d],nc,nd));
   return from(memberOfClass(a,b,na,nb,c,d,nc,nd),change(s('.=s',h),duo(c,d)+'∈#',self));
  });
  const back=cond(target,h=>{
   let l=s('.Zr',na,nb,nd),r=s('.Zr',nc,nd,nb);
   const first=tr(h,call('.+s',[b,c],nb,nc),add(a,d));
   l=change(first,z+'='+Z('#',add(b,d)),l);
   l=change(call('.+s',[b,d],nb,nd),z+'='+Z(add(c,b),'#'),l);
   return tr(l,s('.=s',r),z);
  });
  return same(forward,back);
 }
 function integer(z,h,goal,w,body){
  const m=change(s('dZ'),z+'∈#',h);
  const ex=from(s('drepl',z,'Z(x)','x',cart),m),renamed=s('mcnt',ex,'{'+w+'}');
  return use(renamed,w,w+'∈('+cart+')∧Z('+w+')='+z,goal,k=>body(left(k),right(k)));
 }
 function interchange(a,b,c,d,na,nb,nc,nd){
  const ab=a+'+'+b,ac=a+'+'+c,start='('+ab+')+('+c+'+'+d+')';
  const one=s('.=s',call('.+a',[ab,c,d],nt('+',a,b,na,nb),nc,nd));
  const two=change(call('.setAddSwap',[a,b,c],na,nb,nc),start+'=(#+('+d+'))',one);
  return tr(two,call('.+a',[ac,b,d],nt('+',a,c,na,nc),nb,nd),start);
 }
 function choose(ex,w,goal,f){
  const renamed=s('mcnt',ex,'{'+w+'}'),body=p.hs.getP(String(renamed)).ast.nodes[1].toString();
  return use(renamed,w,body,goal,f);
 }
 function unique(v,P,t,known,identify){
  const allCases=all(v,()=>{
   const yes=cond(P(v),identify),back=cond(v+'='+t,h=>change(s('.=s',h),P('#'),known));
   return same(yes,back);
  });
  const signed='∀'+v+':(('+P(v)+')↔'+v+'=#w)';
  return to(s('d\\e!',v,P(v),'#w'),E('#w',signed,t,allCases));
 }
 for(const i of inputs)s('hyp',i.toString());
 const start=p.cmds.length;
 switch(n){
 case 49:{const ba=s('a1','A','B');s('a1','B→A','C');s('a1','(B→A)→C→B→A','A');s('mp',3,2);s('a2','A','B→A','C→B→A');mp(mp(5,4),ba);break;}
 case 344:cond('∀x:x∈y',h=>{
  const ex=spec(s('asep','u','r','t','¬t∈t'),'y'),q='∀y:∀x:x∈y';
  return use(ex,'r','∀t:(t∈r↔t∈y∧¬t∈t)',q,j=>L(q,spec(j,'r'),spec(h,'r')));
 });break;
 case 356:{
  const negative=spec(s('apn3'),'0');
  const distinct=all('x',()=>{
   const impossible=cond('∀y:x=y',h=>change(spec(h,'0'),'S(0)=#',s('.=s',spec(h,'S(0)'))));
   return L('¬∀y:x=y',negative,impossible);
  });
  L('¬((∀x:¬∀y:x=y)→¬∀y:y=y)',distinct,s('va7','y','y'));break;
 }
 case 359:cond('∀x:∀y:¬x=y',h=>L('∀y:¬y=y',spec(h,'t','t'),s('a7','t')));break;
 case 371:cond('∀$2:($0↔$1)',h=>{const a=cond('∀$2:$0',u=>all('$2',()=>L('$1',spec(h,'$2'),spec(u,'$2'))));const b=cond('∀$2:$1',u=>all('$2',()=>L('$0',spec(h,'$2'),spec(u,'$2'))));return L('(∀$2:$0)↔(∀$2:$1)',a,b)});break;
 case 390:case 418:{
  const x='$0',P='$1',Q='$2',EP='∃$0:$1',EQ='∃$0:$2',orig='∃$0:($1∨$2)';
  const target='('+EP+')∨('+(n===390?Q:EQ)+')';
  const a=cond(orig,h=>use(h,x,P+'∨'+Q,target,u=>{
   const l=cond(P,k=>L(target,E(x,P,x,k)));
   const r=cond(Q,k=>L(target,n===390?k:E(x,Q,x,k)));
   return L(target,l,r,u);
  }));
  const b=cond(target,h=>{
   const mk=(st,k)=>E(x,P+'∨'+Q,x,L(P+'∨'+Q,k));
   const l=cond(EP,k=>use(k,x,P,orig,j=>mk(P,j)));
   const r=n===390?cond(Q,k=>mk(Q,k)):cond(EQ,k=>use(k,x,Q,orig,j=>mk(Q,j)));
   return L(orig,l,r,h);
  });same(a,b);break;
 }
 case 391:{
  const a=cond('∀$0:($1∧$2)',h=>and(all('$0',()=>left(spec(h,'$0'))),right(spec(h,'$0'))));
  const b=cond('(∀$0:$1)∧$2',h=>all('$0',()=>and(spec(left(h),'$0'),right(h))));
  same(a,b);break;
 }
 case 403:{
  const arrow=(a,b,c,d)=>cond('∀'+a+':∃'+b+':f('+a+')=g('+b+')',h=>all(c,()=>{
   const p='f('+c+')=g('+b+')',q='f('+c+')=g('+d+')';
   return use(spec(h,c),b,p,'∃'+d+':'+q,k=>E(d,q,b,k));
  }));
  same(arrow('x','y','m','n'),arrow('m','n','x','y'));break;
 }
 case 433:{
  const target='∃$1:∃$0:$2';
  cond('∃$0:∃$1:$2',h=>use(h,'$0','∃$1:$2',target,i=>use(i,'$1','$2',target,j=>E('$1','∃$0:$2','$1',E('$0','$2','$0',j)))));break;
 }
 case 435:{
  const target='∀$1:∃$0:$2';
  cond('∃$0:∀$1:$2',h=>use(h,'$0','∀$1:$2',target,i=>all('$1',()=>E('$0','$2','$0',spec(i,'$1')))));break;
 }
 case 392:{const forward=cond('$a1∈$b1',h=>eq(2,0,'$a2∈#',eq(1,0,'#∈$b1',h)));const back=cond('$a2∈$b2',h=>eq(s('.=s',1),0,'#∈$b1',eq(s('.=s',2),0,'$a2∈#',h)));L('$a1∈$b1↔$a2∈$b2',forward,back);break;}
 case 420: E('$0','$0=$1','$1',s('a7','$1'));break;
 case 472:spec(1,'$y');break;
 case 445:case 446:{
  function antisym(a,b,ab,ba){
   return ext(a,b,t=>{
    const arrow=(x,y,h)=>spec(s('<<.<>1',sub(x,y,t),h),t);
    return L(t+'∈'+a+'↔'+t+'∈'+b,arrow(a,b,ab),arrow(b,a,ba));
   });
  }
  if(n===445)all('x',()=>all('y',()=>cond('x⊂y',ab=>cond('y⊂x',ba=>antisym('x','y',ab,ba)))));
  else cond('($x⊂$y)∧($y⊂$x)',h=>antisym('$x','$y',s('./\\1',h),s('./\\2',h)));
  break;
 }
 case 455:cond('x⊂y',h=>cond('y⊂z',j=>{const g=all('t',()=>L('t∈x→t∈z',spec(L('∀t:(t∈x→t∈y)',sub('x','y','t'),h),'t'),spec(L('∀t:(t∈y→t∈z)',sub('y','z','t'),j),'t')));return L('x⊂z',g,sub('x','z','t'))}));break;
 case 486:{const h=all('t',()=>s('.i','t∈$0'));L('$0⊂$0',h,sub('$0','$0','t'));break;}
 case 460:empty();break;
 case 461:all('x',()=>all('y',()=>{const P='∀z:(z∈a↔z∈x∧z∈y)';return L('¬∀a:¬('+P+')',spec(s('asep','x','a','z','z∈y'),'x'),s('d\\e','a',P));}));break;
 case 463:all('x',()=>all('y',()=>onlySet('a','z','z∈x∧z∈y',spec(s('asep','x','a','z','z∈y'),'x'))));break;
 case 470:{
  function transport(P,Q){const d='∀$x:('+P+'↔$x=#w)',q='∀$x:('+Q+'↔$x=#w)';
   return cond('∃!$x:'+P,h=>use(from(s('d\\e!','$x',P,'#w'),h),'#w',d,'∃!$x:'+Q,j=>{
    const eqv=all('$x',()=>L(Q+'↔$x=#w',spec(1,'$x'),spec(j,'$x')));
    return to(s('d\\e!','$x',Q,'#w'),E('#w',q,'#w',eqv));
   }));
  }
  same(transport('$1','$2'),transport('$2','$1'));break;
 }
 case 479:{
  const f='∀$4:∃$3:∀$2:∃$0:∀$x:$1';
  cond(f,h=>s('mcnt',mp(s('.i',f),h),'{{5,$z}}'));break;
 }
 case 497:{
  const ea='∃x:$a',eb='∃y:$b',both='∃x:∃y:($a∧$b)',target='('+ea+')∧('+eb+')';
  const a=cond(both,h=>use(h,'x','∃y:($a∧$b)',target,i=>use(i,'y','$a∧$b',target,j=>and(E('x','$a','x',left(j)),E('y','$b','y',right(j))))));
  const b=cond(target,h=>use(left(h),'x','$a',both,i=>use(right(h),'y','$b',both,j=>E('x','∃y:($a∧$b)','x',E('y','$a∧$b','y',and(i,j))))));
  same(a,b);break;
 }
 case 491:s('BookUnique','x','∀y:¬y∈x','z');break;
 case 494:{
  const original=empty(),C=x=>'∀y:¬y∈'+x;
  const renamed=s('mcnt',original,'{#empty,y}');
  const e=use(renamed,'#empty',C('#empty'),'∃x:'+C('x'),j=>E('x',C('x'),'#empty',j));
  const u=all('x',()=>all('z',()=>cond('('+C('x')+')∧('+C('z')+')',h=>ext('x','z',t=>L(t+'∈x↔'+t+'∈z',spec(left(h),t),spec(right(h),t))))));
  to(s('BookUnique','x',C('x'),'z'),and(e,u));break;
 }
 case 509:swap('$0','$1');break;
 case 505:all('x',()=>all('y',()=>{
  const P='a=x∨a=y',d='∀a:(a∈z↔('+P+'))',u='#base';
  const pair=spec(s('mcnt',s('apair'),'{#a,#b,#base}'),'x','y');
  const ex=use(pair,u,'x∈#base∧y∈#base','∃z:'+d,h=>bounded(u,'z','a',P,()=>{
   const x=cond('a=x',e=>change(s('.=s',e),'#∈#base',left(h)));
   const y=cond('a=y',e=>change(s('.=s',e),'#∈#base',right(h)));
   return L('('+P+')→a∈#base',x,y);
  }));return onlySet('z','a',P,ex);
 }));break;
 case 511:L('$0∈{$0,$1}',s('a7','$0'),pair('$0','$0','$1'));break;
 case 513:all('a',()=>cond('∃x:x∈a',h=>use(h,'x','x∈a','¬a∈{{},{}}',a=>{const e=cond('a∈{{},{}}',b=>{const same=L('a={}',pair('a','{}','{}'),b);return eq(same,0,'x∈#',a)});return L('¬a∈{{},{}}',e,spec(s('d{}'),'x'));})));break;
 case 518:{const a=cond('{a}={b}',h=>{const m=L('a∈{a}',sing('a','a'),s('a7','a'));return L('a=b',eq(h,0,'a∈#',m),sing('a','b'))});const b=cond('a=b',h=>eq(h,0,'{a}={#}',s('a7','{a}')));L('{a}={b}↔a=b',a,b);break;}
 case 519:ext('$c＼($a∪$b)','($c＼$a)∩($c＼$b)',t=>{
  const l=t+'∈($c＼($a∪$b))',r=t+'∈(($c＼$a)∩($c＼$b))';
  const u=s('d\\u',t,'$a','$b'),left=difference(t,'$c','$a∪$b'),da=difference(t,'$c','$a'),db=difference(t,'$c','$b');
  const x=L(l+'↔('+t+'∈$c∧¬('+t+'∈$a∨'+t+'∈$b))',left,u);
  const y=s('.<>r/\\',da,db),d=s('d\\i',t,'$c＼$a','$c＼$b');
  return L(l+'↔'+r,x,s('.<>t',d,y));
 });break;
 case 522:{
  const h=cond('a∈{{a}}',k=>{
   const single=to(sing('a','a'),s('a7','a')),empty=spec(s('d{}'),'a');
   const no=cond('{a}={}',j=>change(j,'a∈#',single));
   const ex=mp(spec(s('areg'),'{a}'),L('¬{a}={}',no,empty));
   return use(ex,'y','y∈{a}∧y∩{a}={}','a∈{}',j=>{
    const ya=from(sing('y','a'),left(j)),az=from(sing('a','{a}'),k);
    const ina=change(s('.=s',az),'a∈#',single),iny=change(s('.=s',ya),'a∈#',ina);
    return change(right(j),'a∈#',to(s('d\\i','a','y','{a}'),and(iny,single)));
   });
  });L('¬a∈{{a}}',h,spec(s('d{}'),'a'));break;
 }
 case 530:{const sw=swap('a','b');
  const x=cond('{a,b}={b,c}',h=>mp(s('.setUnordered2','b','a','c'),change(sw,'#={b,c}',h)));
  const y=cond('a=c',h=>change(h,'{a,b}={b,#}',sw));same(x,y);break;
 }
 case 532:{
  const outer='{{$a},{$a,$b}}';
  const sa='{$a}',sc='{$c}',ab='{$a,$b}',cd='{$c,$d}';
  const inPair=(v,a,b)=>L(v+'∈{'+a+','+b+'}',pair(v,a,b),s('a7',v));
  const inR=change(1,sa+'∈#',inPair(sa,sa,ab)),cases=from(pair(sa,sc,cd),inR);
  const f=cond(sa+'='+sc,h=>from(sing('$a','$c'),change(h,'$a∈#',to(sing('$a','$a'),s('a7','$a')))));
  const g=cond(sa+'='+cd,h=>s('.=s',from(sing('$c','$a'),change(s('.=s',h),'$c∈#',inPair('$c','$c','$d')))));
  const ac=L('$a=$c',cases,f,g);
  const reduced=change(s('.=s',ac),outer+'={{#},{#,$d}}',1);
  const sets=mp(s('.setUnordered2',sa,ab,'{$a,$d}'),reduced);
  and(ac,mp(s('.setUnordered2','$a','$b','$d'),sets));break;
 }
 case 557:{s('.setXi','1','ℕ','2','ℕ');mp(mp(p.hs.getP('-1').id,s('.1@N')),s('.2@N'));break;}
 case 555:all('x',()=>all('y',()=>{
  const rows=productRows('x','y'),D='union('+rows+')',t='(a,b)';
  const member=t+'∈'+D,domain='a∈x∧b∈y',r='{(#i,#j)|#j∈y}',row='{(a,#j)|#j∈y}';
  const allPairs=all('a',()=>all('b',()=>{
   const forward=cond(domain,h=>{
    const er=E('#j','#j∈y∧(a,#j)='+t,'b',and(right(h),s('a7',t)));
    const inRow=to(s('drepl',t,'(a,#j)','#j','y'),er);
    const pre=E('#i','#i∈x∧'+r+'='+row,'a',and(left(h),s('a7',row)));
    const inRows=to(s('drepl',row,r,'#i','x'),pre);
    return to(s('dunion',t,rows,'#u'),E('#u',t+'∈#u∧#u∈'+rows,row,and(inRow,inRows)));
   });
   const back=cond(member,h=>asPair(t,'x','y',h,domain,(i,j,e)=>
    and(change(call('.setPair1',['#i','#j','a','b'],e),'#∈x',i),change(call('.setPair2',['#i','#j','a','b'],e),'#∈y',j))));
   return same(forward,back);
  }));
  return E('d','∀a:∀b:((a∈x∧b∈y)↔(a,b)∈d)',D,allPairs);
 }));break;
 case 559:all('a',()=>all('b',()=>all('x',()=>cond('x∈(a×b)',h=>{
  const rows=productRows('a','b'),entry=change(s('d\\x','a','b','#i','#j'),'x∈#',h);
  const Q='∃!m:∃!n:x=(m,n)',inner='∃!n:x=(m,n)';
  return asPair('x','a','b',entry,Q,(_i,_j,pair)=>{
   const witness=all('m',()=>{
    const forward=cond(inner,u=>{
     const ordinary=left(from(s('BookUnique','n','x=(m,n)','#k'),u));
     return use(ordinary,'n','x=(m,n)','m=#i',j=>{
      const eqPairs=change(s('.=s',pair),'#=(m,n)',j);
      return s('.=s',call('.setPair1',['#i','#j','m','n'],eqPairs));
     });
    });
    const backward=cond('m=#i',mi=>{
     const xn=change(s('.=s',mi),'(#,#j)=x',pair),ix=s('.=s',xn);
     const allN=all('n',()=>{
      const f=cond('x=(m,n)',j=>call('.setPair2',['m','n','m','#j'],change(j,'#=(m,#j)',ix)));
      const g=cond('n=#j',e=>change(s('.=s',e),'x=(m,#)',ix));
      return same(f,g);
     });
     return to(s('d\\e!','n','x=(m,n)','#j'),E('#j','∀n:(x=(m,n)↔n=#j)','#j',allN));
    });return same(forward,backward);
   });
   return to(s('d\\e!','m',inner,'#i'),E('#i','∀m:(('+inner+')↔m=#i)','#i',witness));
  });
 }))));break;
 case 549:ext('$x∩$y','{$z∈$x|$z∈$y}',t=>
  L(t+'∈($x∩$y)↔'+t+'∈{$z∈$x|$z∈$y}',s('d\\i',t,'$x','$y'),sepMember(t,'$z','$x','$z∈$y')));break;
 case 551:L('¬0∈(ℕ＼{0})',difference('0','ℕ','{0}'),sing('0','0'),s('a7','0'));break;
 case 566:all('x',()=>cond('x∈(ℕ＼{0})',h=>{
  const pred=mp(mp(spec(s('.pred'),'x'),L('x∈ℕ',h,difference('x','ℕ','{0}'))),
   L('¬x=0',h,difference('x','ℕ','{0}'),sing('x','0')));
  return use(pred,'z','x=S(z)∧z∈ℕ','∃y:x=S(y)',j=>E('y','x=S(y)','z',left(j)));
 }));break;
 case 567:all('x',()=>cond('x∈(ℕ×{0,1})',h=>from(pair('pr2(x)','0','1'),right(s('.Xe',h)))));break;
 case 572:case 573:{
  const b=n===572?'0':'1',nb=b==='0'?s('apn1'):s('.1@N'),orig='Z((0,'+b+'))';
  const shifted=s('.Zr',s('apn1'),nb,s('.1@N'));
  const c=change(s('.0+1'),orig+'=Z((#,'+b+'+1))',shifted);
  const result=change(s('.'+b+'+1'),orig+'=Z((1,#))',c);
  if(n===573)s('.=s',result);break;
 }
 case 576:{
  const [a,b,c,d,u,v,w,z]=['x1a','x2a','x1b','x2b','y1a','y2a','y1b','y2b'];
  const one=from(balanced(a,b,c,d,1,2,3,4),9),two=from(balanced(u,v,w,z,5,6,7,8),10);
  const l=interchange(a,u,d,z,1,5,4,8),r=interchange(b,v,c,w,2,6,3,7);
  const start='('+a+'+'+u+')+('+d+'+'+z+')';
  const reroute=change(two,start+'=(('+b+'+'+c+')+#)',change(one,start+'=(#+('+u+'+'+z+'))',l));
  const lhs=tr(reroute,s('.=s',r),start);
  to(balanced(a+'+'+u,b+'+'+v,c+'+'+w,d+'+'+z,nt('+',a,u,1,5),nt('+',b,v,2,6),nt('+',c,w,3,7),nt('+',d,z,4,8)),lhs);
  break;
 }
 case 581:{
  function reconstruct(t,h){
   const e=change(s('d\\x','ℕ','ℕ','#i','#j'),t+'∈#',h);
   const goal='∃#i:∃#j:'+t+'=(#i,#j)';
   const pair=asPair(t,'ℕ','ℕ',e,goal,(_i,_j,p)=>E('#i','∃#j:'+t+'=(#i,#j)','#i',E('#j',t+'=(#i,#j)','#j',s('.=s',p))));
   return mp(s('dpr','#i','#j',t),pair);
  }
  const proof=all('#A',()=>all('#B',()=>cond('#A∈ℤ∧#B∈ℤ∧#A≤#B∧#B≤#A',h=>
   integer('#A',L('#A∈ℤ',h),'#A=#B','#p',(hp,za)=>integer('#B',L('#B∈ℤ',h),'#A=#B','#q',(hq,zb)=>{
    const a='pr1(#p)',b='pr2(#p)',c='pr1(#q)',d='pr2(#q)',p=s('.Xe',hp),q=s('.Xe',hq);
    const na=left(p),nb=right(p),nc=left(q),nd=right(q);
    const xy=change(s('.=s',zb),'Z(#p)≤#',change(s('.=s',za),'#≤#B',L('#A≤#B',h)));
    const yx=change(s('.=s',za),'Z(#q)≤#',change(s('.=s',zb),'#≤#A',L('#B≤#A',h)));
    const f=from(call('dZ<=',['#p','#q'],hp,hq),xy),g=from(call('dZ<=',['#q','#p'],hq,hp),yx);
    const reverse=change(call('.+s',[d,a],nd,na),'('+b+'+'+c+')≤#',change(call('.+s',[c,b],nc,nb),'#≤('+d+'+'+a+')',g));
    const eq=call('.<=s',[a+'+'+d,b+'+'+c],nt('+',a,d,na,nd),nt('+',b,c,nb,nc),f,reverse);
    const classes=to(balanced(a,b,c,d,na,nb,nc,nd),eq);
    const pq=change(s('.=s',reconstruct('#q',hq)),'Z(#p)=Z(#)',change(s('.=s',reconstruct('#p',hp)),'Z(#)='+Z(c,d),classes));
    return change(zb,'#A=#',change(za,'#=Z(#q)',pq));
   })))));
  spec(proof,'$x','$y');break;
 }
 case 578:{
  const a='#A',b='#B',u='#p',v='#q',goal='(#A+#B)∈ℤ';
  const proof=all(a,()=>all(b,()=>cond(a+'∈ℤ',ha=>cond(b+'∈ℤ',hb=>
   integer(a,ha,goal,u,(hp,za)=>integer(b,hb,goal,v,(hq,zb)=>{
    const xy=s('.Xe',hp),uv=s('.Xe',hq),sum=call('dZ+',[u,v],hp,hq);
    const n1=nt('+','pr1(#p)','pr1(#q)',left(xy),left(uv)),n2=nt('+','pr2(#p)','pr2(#q)',right(xy),right(uv));
    const ni=change(s('.=s',sum),'#∈ℤ',s('.@Z',n1,n2));
    return change(zb,'(#A+#)∈ℤ',change(za,'(#+Z(#q))∈ℤ',ni));
   }))))));
  spec(proof,'$1','$2');break;
 }
 case 594:case 596:{
  const a='$x',b='$y',z='$z',zero=s('apn1'),samePos=n===594;
  // Use fixed local coordinates while opening the bounded comprehension in dfZ.
  const r=all('#a',()=>all('#b',()=>all('#c',()=>cond('#a∈ℕ',na=>cond('#b∈ℕ',nb=>cond('#c∈ℕ',nc=>{
   const x='#a',y='#b',k='#c';
   const iff=samePos?balanced(x,y,k,'0',na,nb,nc,zero):balanced(x,y,'0',k,na,nb,zero,nc);
   if(samePos)return change(mp(s('d+1',x),na),'('+Z(x,y)+'='+Z(k,'0')+')↔(#=('+y+'+'+k+'))',iff);
   const iw=change(mp(s('d+1',y),nb),'('+Z(x,y)+'='+Z('0',k)+')↔(('+x+'+'+k+')=#)',iff);
   const f=cond(Z(x,y)+'='+Z('0',k),h=>s('.=s',from(iw,h)));
   const rev=cond(y+'='+x+'+'+k,h=>to(iw,s('.=s',h)));
   return same(f,rev);
  }))))));
  mp(mp(mp(spec(r,a,b,z),1),2),3);break;
 }
 case 671:{
  const tail='z={}∨∃y:(y∈x∧z=y∪{y})',P='∀z:(z∈x→('+tail+'))';
  const theorem=all('z',()=>L('z∈{}→(z={}∨∃y:(y∈{}∧z=y∪{y}))',spec(s('d{}'),'z')));
  E('x',P,'{}',theorem);break;
 }
 case 668:successorSet(p);break;
 case 674:ext('($a∩$b)∪$c','($a∪$c)∩($b∪$c)',t=>{
  const m=A=>t+'∈('+A+')',ab=s('d\\i',t,'$a','$b'),a=s('d\\u',t,'$a','$c'),b=s('d\\u',t,'$b','$c');
  const l=s('.<>t',s('d\\u',t,'$a∩$b','$c'),s('.<>r\\/',ab,s('.<>i',m('$c'))));
  const r=s('.<>t',s('d\\i',t,'$a∪$c','$b∪$c'),s('.<>r/\\',a,b));
  return L(m('($a∩$b)∪$c')+'↔'+m('($a∪$c)∩($b∪$c)'),l,r);
 });break;
 case 720:cond('$0∈ℕ',nx=>{
  const x='$0';
  let last=mp(s('d*1',x),nx),rhs='0';
  for(let j=1;j<=3;j++){
   const k=String(j-1),nk=j===1?s('apn1'):s('.'+k+'@N');
   const rec=call('d*2',[x,k],nx,nk);
   const numeric=change(s('.=s',s('d'+j)),x+'*#='+x+'*'+k+'+'+x,rec);
   last=change(last,x+'*'+j+'=#+'+x,numeric);
   rhs='('+rhs+'+'+x+')';
   if(j===1){last=tr(last,mp(s('.0+',x),nx),x+'*1');rhs=x;}
  }
  return tr(last,call('.+a',[x,x,x],nx,nx,nx),x+'*3');
 });break;
 case 723:case 724:case 725:case 737:{
  const k=n===737?5:4,b=n===723?3:n===724?0:1,commute=n!==737;
  all('x',()=>cond('x∈ℕ',nx=>{
   let val='x',prev=mp(s('d+1','x'),nx);
   for(let j=1;j<=k;j++){
    const num=String(j-1),nj=j===1?s('apn1'):s('.'+num+'@N');
    const rec=call('d+2',['x',num],nx,nj);
    const literal=change(s('.=s',s('d'+j)),'x+#=S(x+'+num+')',rec);
    prev=change(prev,'x+'+j+'=S(#)',literal);val='S('+val+')';
   }
   const sum=commute?k+'+x':'x+'+k;
   const eq=commute?tr(call('.+s',[String(k),'x'],s('.'+k+'@N'),nx),prev,sum):prev;
   let term=val;
   for(let j=0;j<b;j++)term=term.slice(2,-1);
   const forbidden=spec(s('apn3'),term.slice(2,-1));
   const clash=cond(sum+'='+b,h=>{
    let row=change(eq,'#='+b,h),u=val;
    for(let j=b;j>0;j--){
     row=change(s('d'+j),u+'=#',row);u=u.slice(2,-1);row=mp(s('.=Se',u,String(j-1)),row);
    }return row;
   });
   return L('¬('+sum+'='+b+')',clash,forbidden);
  }));break;
 }
 case 598:{const g=mp(mp(s('.<=|>=','$x','$y'),1),2);L('$x≤$y∨$x≥$y',g,s('d>=','$x','$y'));break;}
 case 618:{
  const P=t=>'#sb($0,$1,'+t+')',S=t=>t+'∪{'+t+'}',omega=s('mcnt',s('d\\o'),'{#n,#I,#m}');
  const induction=I=>'{}∈'+I+'∧∀#m:(#m∈'+I+'→'+S('#m')+'∈'+I+')';
  const zero=to(spec(omega,'{}'),all('#I',()=>cond(induction('#I'),left)));
  const next=(t,word)=>to(spec(omega,S(t)),all('#I',()=>cond(induction('#I'),h=>{
   const member=mp(spec(from(spec(omega,t),word),'#I'),h);return mp(spec(right(h),t),member);
  })));
  const C='{#n∈ω|'+P('#n')+'}',member=t=>sepMember(t,'#n','ω',P('#n'));
  cond(P('{}'),base=>cond('∀x:(x∈ω→('+P('x')+'→'+P(S('x'))+'))',step=>{
   const baseC=to(member('{}'),and(zero,base));
   const stepC=all('#m',()=>cond('#m∈'+C,h=>{
    const current=from(member('#m'),h),nw=left(current),nat=next('#m',nw);
    return to(member(S('#m')),and(nat,mp(mp(spec(step,'#m'),nw),right(current))));
   }));
   const ind=and(baseC,stepC);
   return all('x',()=>cond('x∈ω',w=>right(from(member('x'),mp(spec(from(spec(omega,'x'),w),C),ind)))));
  }));break;
 }
 case 646:{
  const u='#u',w='#n',sum=(x,y)=>'('+x+')+('+y+')',S=x=>'S('+x+')',strict=(x,y)=>'('+x+'≤'+y+'∧¬'+x+'='+y+')';
  const F=y=>strict(u,y)+'↔'+u+'∈'+y;
  const universal=all(u,()=>cond(u+'∈ℕ',nu=>{
   const n0=s('apn1'),blank=change(s('.=s',s('d0')),'¬#u∈#',spec(s('d{}'),u));
   const bound=cond(u+'≤0',h=>use(from(le(u,'0',nu,n0),h),'#d',diffBody(u,'0'),u+'=0',j=>
    left(call('.+=0',[u,'#d'],nu,left(j),right(j)))));
   const base=L(F('0'),bound,blank);
   const step=all(w,()=>cond(w+'∈ℕ',nw=>cond(F(w),ih=>{
    const sw=S(w),ns=mp(spec(s('apn2'),w),nw);
    const prev=cond(strict(u,sw),h=>{
     const e=from(le(u,sw,nu,ns),left(h));
     return use(e,'#d',diffBody(u,sw),u+'≤'+w,j=>{
      const zd=cond('#d=0',zero=>change(mp(s('d+1',u),nu), '#='+sw,
        change(zero,sum(u,'#')+'='+sw,right(j))));
      const nz=L('¬#d=0',zd,right(h)),nonzero=mp(mp(spec(s('.pred'),'#d'),left(j)),nz);
      return choose(nonzero,'#k',u+'≤'+w,k=>{
       const succEq=change(left(k),sum(u,'#')+'='+sw,right(j));
       const peeled=mp(s('.=Se',sum(u,'#k'),w),change(call('d+2',[u,'#k'],nu,right(k)),'#='+sw,succEq));
       return to(le(u,w,nu,nw),E('#d',diffBody(u,w),'#k',and(right(k),peeled)));
      });
     });
    });
    const next=cond(u+'≤'+w,h=>{
     const rec=call('d+2',[w,'0'],nw,n0),addOne=change(mp(s('d+1',w),nw),sum(w,'S(0)')+'=S(#)',rec);
     const ny=mp(spec(s('apn2'),'0'),n0);
     const up=to(le(w,sw,nw,ns),E('#d',diffBody(w,sw),'S(0)',and(ny,addOne)));
     const lower=s('.<=t',nu,nw,ns,h,up),never=call('.+n<=',[w,'0'],nw,n0);
     const forbidden=change(addOne,'¬#≤'+w,never);
     const equality=cond(u+'='+sw,id=>change(id,'#≤'+w,h));
     return and(lower,L('¬'+u+'='+sw,forbidden,equality));
    });
    const equality=cond(u+'='+w,id=>change(id,u+'≤#',mp(s('.<=i',u),nu)));
    const at=change(s('.=s',s('dS',w)),'('+u+'∈#)↔('+u+'∈'+w+'∨'+u+'∈{'+w+'})',s('d\\u',u,w,'{'+w+'}'));
    const member=L(u+'∈'+sw+'↔('+u+'∈'+w+'∨'+u+'='+w+')',at,sing(u,w));
    return L(F(sw),same(prev,next),ih,member,equality);
   })));
   return mp(mp(s('apn5',F(w),w),base),step);
  }));
  const at=mp(spec(universal,'$x'),1);mp(spec(at,'$y'),2);break;
 }
 case 653:{
  const W='ω',power='pow(ω)',R='#R',T='Equiv(ω,pow(ω))';
  const rel=(x,y)=>'Rel('+x+','+R+','+y+')',image=(x,y)=>y+'∈'+power+'∧'+rel(x,y);
  const notImage=z=>'∀#value:(('+image(z,'#value')+')→¬'+z+'∈#value)';
  const D='{#row∈ω|'+notImage('#row')+'}',entry=z=>sepMember(z,'#row',W,notImage('#row'));
  const falsehood='¬{}={}';
  const clash=cond(T,h=>{
   const ex=from(spec(s('dEquiv'),W,power),h);
   return choose(ex,R,falsehood,bijection=>{
    const subset=to(sub(D,W,'#u'),all('#u',()=>cond('#u∈'+D,i=>left(from(entry('#u'),i)))));
    const dp=to(s('dpow',D,W),subset),pre=mp(spec(right(bijection),D),dp);
    const ordinary=left(from(s('BookUnique','x','x∈ω∧'+rel('x',D),'#other'),pre));
    return choose(ordinary,'#t',falsehood,j=>{
     const t='#t',tD=t+'∈'+D,domain=left(j),at=right(j),dEdge=and(dp,at),mem=entry(t);
     const last=cond(tD,i=>mp(spec(right(from(mem,i)),D),dEdge));
     const absent=L('¬'+tD,last);
     const only=mp(spec(left(bijection),t),domain);
     const u=right(from(s('BookUnique','y',image(t,'y'),'#other'),only));
     const noMember=all('#value',()=>cond(image(t,'#value'),k=>{
      const id=mp(spec(spec(u,D),'#value'),and(dEdge,k));
      return change(id,'¬#t∈#',absent);
     }));
     const present=to(mem,and(domain,noMember));
     return L(falsehood,present,absent);
    });
   });
  });
  L('¬'+T,clash,s('a7','{}'));break;
 }
 case 649:{
  const W='ω',D='(ω∪{ω})',product='ω×'+D,S=t=>'S('+t+')',m=(t,set)=>t+'∈'+set;
  const B=(a,b)=>'(('+a+'=0∧'+b+'=ω)∨('+b+'∈ω∧'+a+'='+S(b)+'))';
  const R='{#pair∈('+product+')|'+B('pr1(#pair)','pr2(#pair)')+'}',rel=(a,b)=>'Rel('+a+','+R+','+b+')';
  const graph=all('#a',()=>all('#b',()=>cond('#a∈ω',na=>cond('#b∈'+D,nb=>{
   const a='#a',b='#b',ab='(#a,#b)',domain=s('.Xi',na,nb),raw=sepMember(ab,'#pair',product,B('pr1(#pair)','pr2(#pair)'));
   const entry=m(ab,R),initial=L(entry+'↔'+B('pr1('+ab+')','pr2('+ab+')'),raw,domain);
   const mapped=change(s('.Pr2',a,b),'('+entry+')↔'+B(a,'#'),change(s('.Pr1',a,b),'('+entry+')↔'+B('#','pr2('+ab+')'),initial));
   const def=spec(s('dRel'),a,b,R);
   const forward=cond(rel(a,b),h=>use(from(def,h),'f','f∈'+R+'∧f='+ab,B(a,b),j=>from(mapped,change(right(j),'#∈'+R,left(j)))));
   const back=cond(B(a,b),h=>to(def,E('f','f∈'+R+'∧f='+ab,ab,and(to(mapped,h),s('a7',ab)))));
   return same(forward,back);
  }))));
  const G=(x,y,nx,ny)=>mp(mp(spec(graph,x,y),nx),ny);
  const single=to(sing(W,W),s('a7',W)),empty=spec(s('d{}'),W);
  const no=cond('{ω}={}',j=>change(j,'ω∈#',single)),ex=mp(spec(s('areg'),'{ω}'),L('¬{ω}={}',no,empty));
  const notself=cond('ω∈ω',h=>use(ex,'y','y∈{ω}∧y∩{ω}={}','ω∈{}',j=>{
   const eq=from(sing('y',W),left(j)),mem=change(s('.=s',eq),'ω∈#',h);
   return change(right(j),'ω∈#',to(s('d\\i',W,'y','{ω}'),and(mem,single)));
  }));
  const well=L('¬ω∈ω',notself,empty),un=t=>s('d\\u',t,W,'{ω}');
  const nzero=s('.N@ω',s('apn1')),dw=L('ω∈'+D,un(W),single);
  const forward=all('x',()=>cond('x∈ω',nx=>{
   const P=t=>m(t,D)+'∧'+rel('x',t),goal='∃!y:('+P('y')+')';
   const zero=cond('x=0',h=>{
    const r=to(G('x',W,nx,dw),L(B('x',W),h,s('a7',W)));
    return unique('y',P,W,and(dw,r),pj=>{
     const b=from(G('x','y',nx,left(pj)),right(pj));
     const neq=cond('x=S(y)',k=>change(k,'#=0',h));
     return L('y=ω',b,neq,spec(s('apn3'),'y'));
    });
   });
   const nonzero=cond('¬x=0',h=>{
    const pred=mp(mp(spec(s('.pred'),'x'),s('.ω@N',nx)),h);
    return choose(pred,'#k',goal,pred=>{
     const eq=left(pred),nk=s('.N@ω',right(pred)),dk=L('#k∈'+D,un('#k'),nk);
     const r=to(G('x','#k',nx,dk),L(B('x','#k'),nk,eq));
     return unique('y',P,'#k',and(dk,r),pj=>{
      const b=from(G('x','y',nx,left(pj)),right(pj));
      const equal=L('x=S(y)',h,b),sameS=change(equal,'#=S(#k)',eq);
      return mp(s('.=Se','y','#k'),sameS);
     });
    });
   });
   return L(goal,zero,nonzero);
  }));
  const back=all('y',()=>cond(m('y',D),dy=>{
   const P=t=>m(t,W)+'∧'+rel(t,'y'),goal='∃!x:('+P('x')+')';
   const top=cond('y=ω',h=>{
    const noty=change(s('.=s',h),'¬#∈ω',well),r=to(G('0','y',nzero,dy),L(B('0','y'),h,s('a7','0')));
    return unique('x',P,'0',and(nzero,r),pj=>L('x=0',from(G('x','y',left(pj),dy),right(pj)),noty));
   });
   const ordinary=cond('y∈ω',ny=>{
    const sy='S(y)',ns=s('.N@ω',mp(spec(s('apn2'),'y'),s('.ω@N',ny)));
    const neq=cond('y=ω',h=>change(h,'#∈ω',ny)),noty=L('¬y=ω',neq,well);
    const r=to(G(sy,'y',ns,dy),L(B(sy,'y'),ny,s('a7',sy)));
    return unique('x',P,sy,and(ns,r),pj=>L('x=S(y)',from(G('x','y',left(pj),dy),right(pj)),noty));
   });
   return L(goal,dy,un('y'),sing('y',W),top,ordinary);
  }));
  const P='(∀x:(x∈ω→∃!y:(y∈'+D+'∧Rel(x,r,y))))∧∀y:(y∈'+D+'→∃!x:(x∈ω∧Rel(x,r,y)))';
  to(spec(s('dEquiv'),W,D),E('r',P,R,and(forward,back)));break;
 }
 case 663:all('x',()=>all('y',()=>{
  const P='w∈x∨w∈y',container='{x,y}',d='∀w:(w∈z↔('+P+'))';
  const ax=spec(s('mcnt',s('aunion'),'{#collection,#big,#s,#m}'),container);
  const premise='∀#s:∀#m:(#m∈#s→#s∈{x,y}→#m∈#big)';
  return use(ax,'#big',premise,'∃z:'+d,h=>bounded('#big','z','w',P,()=>{
   const a=L('x∈{x,y}',pair('x','x','y'),s('a7','x')),b=L('y∈{x,y}',pair('y','x','y'),s('a7','y'));
   return L('('+P+')→w∈#big',spec(h,'x','w'),a,spec(h,'y','w'),b);
  }));
 }));break;
 case 666:all('x',()=>{
  const ax=spec(s('mcnt',s('apow'),'{#set,#large,#q}'),'x'),d='∀z:(z∈y↔z⊂x)';
  return use(ax,'#large','∀#q:(#q⊂x→#q∈#large)','∃y:'+d,h=>bounded('#large','y','z','z⊂x',()=>spec(h,'z')));
 });break;
 case 741:cond('($x∈ℕ∧$y∈ℕ∧$x≤$y∧$y≤$x)',h=>L('$x=$y',s('.<=s','$x','$y'),h));break;
 case 743:cond('($x∈ℕ∧$y∈ℕ∧$z∈ℕ∧$x≤$y∧$y≤$z)',h=>s('.<=t',...['$x∈ℕ','$y∈ℕ','$z∈ℕ','$x≤$y','$y≤$z'].map(x=>L(x,h))));break;
 case 745:case 747:{
  const x='$x',y='$y',z='$z',a='$x+$z',b='$y+$z',forward=n===745;
  const A=forward?x:a,B=forward?y:b,C=forward?a:x,D=forward?b:y;
  const given='('+A+')≤('+B+')',goal='('+C+')≤('+D+')';
  cond('$x∈ℕ∧$y∈ℕ∧$z∈ℕ∧('+given+')',h=>{
   const [nx,ny,nz]=[x,y,z].map(t=>L(t+'∈ℕ',h)),na=nt('+',x,z,nx,nz),nb=nt('+',y,z,ny,nz);
   const e=from(le(A,B,forward?nx:na,forward?ny:nb),L(given,h));
   return use(e,'#d',diffBody(A,B),goal,d=>{
    const nd=left(d),eq=right(d),swap=call('.setAddSwap',[x,z,'#d'],nx,nz,nd);
    const result=forward?change(eq,'(('+a+')+#d)=#+'+z,swap):
     call('.+e',[x+'+#d',y,z],nt('+',x,'#d',nx,nd),ny,nz,change(swap,'#=('+b+')',eq));
    return to(le(C,D,forward?na:nx,forward?nb:ny),E('#d',diffBody(C,D),'#d',and(nd,result)));
   });
  });break;
 }
 case 749:cond('$x∈ℕ∧$y∈ℕ',h=>{
  const nx=left(h),ny=right(h),prod='$x*$y',np=nt('*','$x','$y',nx,ny);
  const plus=call('.<=+',['$x',prod],nx,np);
  const com=call('.+s',['$x',prod],nx,np),mul=call('d*2',['$x','$y'],nx,ny);
  return change(s('.=s',mul),'$x≤#',change(com,'$x≤#',plus));
 });break;
 case 751:cond('$x∈ℕ∧$y∈ℕ∧$z∈ℕ∧$x≤$y',h=>mulMonotone('$x','$y','$z',...['$x∈ℕ','$y∈ℕ','$z∈ℕ','$x≤$y'].map(t=>L(t,h))));break;
 case 753:cond('$x∈ℕ∧$y∈ℕ∧$z∈ℕ∧$x*S($z)≤$y*S($z)',h=>{
  const [x,y,z]=['$x','$y','$z'],a=x+'*S('+z+')',b=y+'*S('+z+')',nx=L(x+'∈ℕ',h),ny=L(y+'∈ℕ',h),nz=L(z+'∈ℕ',h);
  const ns=mp(spec(s('apn2'),'$z'),nz),ord=call('.<=|>=',[x,y],nx,ny);
  const alt=cond(y+'≤'+x,k=>{
   const ba=mulMonotone(y,x,'S($z)',ny,nx,ns,k);
   const prod=call('.<=s',[a,b],nt('*',x,'S($z)',nx,ns),nt('*',y,'S($z)',ny,ns),L(a+'≤'+b,h),ba);
   return change(call('.*e',[x,y,z],nx,ny,nz,prod),x+'≤#',mp(s('.<=i',x),nx));
  });
  return L(x+'≤'+y,ord,alt);
 });break;
 case 755:cond('x∈ℕ',h=>{
  const z=s('apn1'),one=s('.1@N'),mul=call('.S*',['0','x'],z,h);
  const sum=change(mp(s('.0*','x'),h),'S(0)*x=#+x',mul);
  const unit=change(s('.=s',s('d1')),'#*x=x',change(mp(s('.0+','x'),h),'S(0)*x=#',sum));
  const divides=(a,b,k,na,nb,nk,e)=>to(mp(mp(spec(s('d/|'),a,b),na),nb),E('z','z∈ℕ∧'+a+'*z='+b,k,and(nk,e)));
  return and(divides('1','x','x',one,h,h,unit),divides('x','0','0',h,z,z,mp(s('d*1','x'),h)));
 });break;
 case 790:{
  const base=spec(s('apn3'),'0'),P='¬S(x)=x';
  const one=all('x',()=>cond('x∈ℕ',_=>cond(P,h=>L('¬S(S(x))=S(x)',spec(s('apn4'),'S(x)','x'),h))));
  const noFixed=mp(mp(s('apn5',P,'x'),base),one);
  const fake=s('apn5x','t=0∨¬t=x','t'),zero=L('0=0∨¬0=x',s('a7','0'));
  const step=all('x',()=>cond('x∈ℕ',h=>L('(x=0∨¬x=x)→(S(x)=0∨¬S(x)=x)',mp(spec(noFixed,'x'),h))));
  const bad=mp(spec(mp(mp(fake,zero),step),'1'),s('.1@N'));
  const nzero=change(s('.=s',s('d1')),'¬#=0',base);
  L('$1',bad,nzero,s('a7','1'));break;
 }
 case 794:{
  const ax=spec(s('mcnt',s('asepx','¬z∈y'),'{#c,#s,#t}'),'{a}');
  const elem=to(sing('a','a'),s('a7','a'));
  use(ax,'#s','∀#t:(#t∈#s↔#t∈{a}∧¬#t∈#s)','$1',h=>L('$1',spec(h,'a'),elem));break;
 }
 case 1711:{
  const prop='∀x:(({}∈x∧∀y:(y∈x→y∪{y}∈x))→n∈x)',I='#I';
  const q='∃!o:∀n:(n∈o↔('+prop+'))',ind='{}∈#I∧∀y:(y∈#I→y∪{y}∈#I)';
  use(s('mcnt',s('ainf'),'{#I}'),I,ind,q,h=>{
   const exists=bounded(I,'o','n',prop,()=>cond(prop,k=>mp(spec(k,I),h)));
   return onlySet('o','n',prop,exists);
  });break;
 }
 case 1719:all('a',()=>all('b',()=>{
  const R='{(a,b)}',base=to(spec(s('dRel'),'a','b',R),
    E('f','f∈'+R+'∧f=(a,b)','(a,b)',and(to(sing('(a,b)','(a,b)'),s('a7','(a,b)')),s('a7','(a,b)'))));
  const rel=(x,y)=>'Rel('+x+','+R+','+y+')';
  function direction(forward){
   const fixed=forward?'x':'y',other=forward?'y':'x',origin=forward?'a':'b',dest=forward?'b':'a';
   const P=other+'∈{'+dest+'}∧'+rel('x','y');
   return all(fixed,()=>cond(fixed+'∈{'+origin+'}',input=>{
    const at=from(sing(fixed,origin),input);
    const r=change(s('.=s',at),forward?rel('#','b'):rel('a','#'),base);
    const both=all(other,()=>{
     const f=cond(P,h=>from(sing(other,dest),left(h)));
     const b=cond(other+'='+dest,h=>and(to(sing(other,dest),h),change(s('.=s',h),forward?rel(fixed,'#'):rel('#',fixed),r)));
     return same(f,b);
    });
    return to(s('d\\e!',other,P,'#w'),E('#w','∀'+other+':(('+P+')↔'+other+'=#w)',dest,both));
   }));
  }
  const P='(∀x:(x∈{a}→∃!y:(y∈{b}∧Rel(x,r,y))))∧∀y:(y∈{b}→∃!x:(x∈{a}∧Rel(x,r,y)))';
  return to(spec(s('dEquiv'),'{a}','{b}'),E('r',P,R,and(direction(true),direction(false))));
 }));break;
 case 1732:{
  const q='∃!x:∀z:(z∈x↔$0)',I='#I';
  use(s('mcnt',2,'{#I}'),I,'∀z:($0→z∈#I)',q,h=>onlySet('x','z','$0',bounded(I,'x','z','$0',()=>spec(h,'z'))));break;
 }
 default:return;
 }
 return p.cmds.slice(start);
}

