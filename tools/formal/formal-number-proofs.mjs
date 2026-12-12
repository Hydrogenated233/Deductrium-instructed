import {proof} from './formal-worked-proofs.mjs';

// All helpers emit ordinary workbench commands. In particular, numeric
// inequality peels off successors rather than consulting JavaScript as an axiom.
export function buildNumberProofs(line,rules){
 if(![733,757,770,774,775,777,779,780].includes(line))return null;
 const sheets=[];
 let current=rules,p,s,mp,spec,L,E;
 function sheet(title,why,body){
   p=proof(current);({step:s,mp,spec,logic:L,exists:E}=p);
   body();sheets.push({title,why,commands:p.cmds});current=p.hs.rules;
 }
 const N=x=>'('+x+')∈ℕ',eq=(x,y)=>'('+x+')=('+y+')',le=(x,y)=>'('+x+')≤('+y+')';
 const add=(x,y)=>'('+x+')+('+y+')',mul=(x,y)=>'('+x+')*('+y+')',S=x=>'S('+x+')';
 const neg=f=>'¬('+f+')',and=(x,y)=>s('./\\',x,y);
 const left=h=>s('./\\1',h),right=h=>s('./\\2',h),rev=h=>s('.=s',h);
 const from=(iff,h)=>s('<<.<>1',iff,h),to=(iff,h)=>s('<<.<>2',iff,h);
 const cond=(x,f)=>p.scope('cond',x,f),all=(x,f)=>p.scope('var',x,f);
 const change=(e,pattern,old)=>mp(s('<a8',e,pattern,'#'),old);
 const use=(rule,args,...hs)=>hs.reduce(mp,s(rule,...args));
 const tr=(a,b,t)=>change(b,eq(t,'#'),a);
 const nat=k=>Number(k)===0?s('apn1'):s('.'+k+'@N');
 const nn=(rule,x,y,h,k)=>use(rule,[x,y],h,k);
 const mulN=(...a)=>nn('.*@N',...a),addN=(...a)=>nn('.+@N',...a);
 const nextN=(x,nx)=>mp(spec(s('apn2'),x),nx);
 const renamed=(r,...vars)=>s('mcnt',r,'{'+vars.join(',')+'}');
 const rule2=(r,a,b,na,nb,w)=>mp(mp(spec(renamed(s(r),'#aa','#bb',w),a,b),na),nb);
 const leDef=(a,b,na,nb,w)=>rule2('d<=',a,b,na,nb,w);
 const divDef=(a,b,na,nb,w)=>rule2('d/|',a,b,na,nb,w);
 function choose(ex,w,f){
   const r=renamed(ex,w),body=p.hs.getP(String(r)).ast.nodes[1].toString();
   return p.eliminate(r,w,body,'',f);
 }
 function cases(test,goal,yes,no){
   const positive=cond(test,yes),negative=cond(neg(test),no);
   return L(goal,positive,negative);
 }
 function pred(x,nx,nonzero,w,f){
   return choose(mp(mp(spec(s('.pred'),x),nx),nonzero),w,f);
 }
 function positiveNumeral(k){
   return change(rev(s('d'+k)),neg(eq('#','0')),spec(s('apn3'),String(k-1)));
 }
 function notEqual(a,b){
   if(a===b)throw Error('equal numerals');
   const bad=eq(a,b);
   const ref=cond(bad,h=>{
     let i=a,j=b;
     while(i&&j){
       h=change(s('d'+i),eq('#',j),h);
       h=change(s('d'+j),eq(S(i-1),'#'),h);
       h=mp(s('.=Se',i-1,j-1),h);--i;--j;
     }
     return i?h:rev(h);
   });
   return L(neg(bad),ref,positiveNumeral(Math.abs(a-b)));
 }
 // For a fixed addend, unfold a+k to S^k(a). Needed before ≤ is introduced.
 function addSuccessors(x,nx,k){
   let proof=use('d+1',[x],nx),term=x;
   for(let j=1;j<=k;j++){
     const rec=nn('d+2',x,j-1,nx,nat(j-1));
     const literal=change(rev(s('d'+j)),eq(add(x,'#'),S(add(x,j-1))),rec);
     proof=change(proof,eq(add(x,j),S('#')),literal);term=S(term);
   }
   return {proof,term};
 }
 function fixedMultiplier(x,nx,m,k){
   const product=mul(x,m),goal=neg(eq(product,k)),stop=Math.floor(k/m)+1;
   function split(v,nv,depth,expand){
     if(depth===stop){
       let t=mul(v,m),nt=mulN(v,m,nv,nat(m)),identity=s('a7',t),lift=v,nlift=nv;
       for(let j=0;j<depth;j++){
         const rec=nn('.S*',lift,m,nlift,nat(m));
         const acc=addSuccessors(t,nt,m),next=change(identity,eq(mul(S(lift),m),add('#',m)),rec);
         identity=tr(next,acc.proof,mul(S(lift),m));
         for(let i=0;i<m;i++){nt=nextN(t,nt);t=S(t);}
         nlift=nextN(lift,nlift);lift=S(lift);
       }
       const identityAtX=change(rev(expand),eq(mul('#',m),t),identity);
       let end=t;for(let i=0;i<k;i++)end=end.slice(2,-1);
       const clash=cond(eq(product,k),h=>{
         let u=t;h=change(identityAtX,eq('#',k),h);
         for(let j=k;j>0;j--){
           h=change(s('d'+j),eq(u,'#'),h);u=u.slice(2,-1);h=mp(s('.=Se',u,j-1),h);
         }
         return h;
       });
       return L(goal,clash,spec(s('apn3'),end.slice(2,-1)));
     }
     const lift=t=>{for(let i=0;i<depth;i++)t=S(t);return t;};
     return cases(eq(v,0),goal,h=>{
       let concrete=change(h,eq(x,lift('#')),expand);
       for(let i=1;i<=depth;i++){
         let ctx='#';for(let j=i;j<depth;j++)ctx=S(ctx);
         concrete=change(rev(s('d'+i)),eq(x,ctx),concrete);
       }
       const numeric=s('.'+depth+'*'+m),v=depth*m;
       let unequal=change(rev(numeric),neg(eq('#',k)),notEqual(v,k));
       return change(rev(concrete),neg(eq(mul('#',m),k)),unequal);
     },h=>{const w='#pred'+depth;return pred(v,nv,h,w,hw=>
       split(w,right(hw),depth+1,change(left(hw),eq(x,lift('#')),expand)));});
   }
   return split(x,nx,0,s('a7',x));
 }
 const diff=(a,b,w)=>N(w)+'∧'+eq(add(a,w),b);
 function lowerSheet(){
   sheet('把一个自然数的上界降低一格','若 x+d=S(k)，分 d=0 和 d=S(e) 两种情况。前者给出 x=S(k)。后者把等式两端的后继消去，得到 x+e=k，正好说明 x≤k。',()=>{
     const x='$x',k='$k',w='#diff',nx=s('hyp',N(x)),nk=s('hyp',N(k)),bound=s('hyp',le(x,S(k)));
     const goal=eq(x,S(k))+'∨'+le(x,k),ns=nextN(k,nk);
     choose(from(leDef(x,S(k),nx,ns,w),bound),w,h=>{
       const nd=left(h),sum=right(h);
       return cases(eq(w,0),goal,z=>{
         const e=change(z,eq(add(x,'#'),S(k)),sum);
         return L(goal,change(use('d+1',[x],nx),eq('#',S(k)),e));
       },nz=>pred(w,nd,nz,'#smaller',hp=>{
         const e='#smaller',ne=right(hp);
         let r=change(left(hp),eq(add(x,'#'),S(k)),sum);
         r=change(nn('d+2',x,e,nx,ne),eq('#',S(k)),r);
         r=mp(s('.=Se',add(x,e),k),r);
         return L(goal,to(leDef(x,k,nx,nk,w),E(w,diff(x,k,w),e,and(ne,r))));
       }));
     });
     s('m','bookLower');
   });
 }
 function enumerate(x,nx,k,bound,goal,work){
   if(k===0){
     return choose(from(leDef(x,0,nx,nat(0),'#rest'),bound),'#rest',h=>
       work(0,left(use('.+=0',[x,'#rest'],nx,left(h),right(h)))));
   }
   const b=change(s('d'+k),le(x,'#'),bound);
   const cut=s('bookLower',nx,nat(k-1),b);
   const opts=change(rev(s('d'+k)),eq(x,'#')+'∨'+le(x,k-1),cut);
   const yes=cond(eq(x,k),e=>work(k,e)),no=cond(le(x,k-1),z=>enumerate(x,nx,k-1,z,goal,work));
   return L(goal,opts,yes,no);
 }
 function factorBound(x,y,nx,ny,nonzero,product,k){
   return pred(y,ny,nonzero,'#pre',h=>{
     const v='#pre',nv=right(h),t=mul(x,v),nt=mulN(x,v,nx,nv);
     let b=nn('.<=+',x,t,nx,nt);
     b=change(nn('.+s',x,t,nx,nt),le(x,'#'),b);
     b=change(rev(nn('d*2',x,v,nx,nv)),le(x,'#'),b);
     b=change(rev(left(h)),le(x,mul(x,'#')),b);
     return change(product,le(x,'#'),b);
   });
 }
 const multi=(n,v,z)=>'∀'+z+':(('+N(z)+'∧'+neg(eq(z,0))+'∧'+le(z,n)+')→'+z+'∣('+v+'))';
 const common=(n,v,z)=>N(v)+'∧'+neg(eq(v,0))+'∧'+multi(n,v,z);
 const commonAt=n=>'∃v:('+common(n,'v','z')+')';
 function divides(x,v,nx,nv,w,nw,h){
   const u='#mult';
   return to(divDef(x,v,nx,nv,u),E(u,N(u)+'∧'+eq(mul(x,u),v),w,and(nw,h)));
 }
 function baseZero(x,nx,bound){
   return choose(from(leDef(x,0,nx,nat(0),'#rest'),bound),'#rest',h=>
     left(use('.+=0',[x,'#rest'],nx,left(h),right(h))));
 }
 function commonSheet(){
   sheet('把新的一个数乘进公倍数','归纳时保留三个条件：公倍数是自然数、它不等于 0、每个在范围内的正数都整除它。已有公倍数 v 后，把 v 乘以新的上界 S(n)。旧的因子仍能整除乘积，新上界也能整除它。',()=>{
     const n='n',z='z',v='#v',base=E('v',common(0,'v',z),1,
       and(and(nat(1),positiveNumeral(1)),all(z,()=>cond(N(z)+'∧'+neg(eq(z,0))+'∧'+le(z,0),h=>
         L(z+'∣1',baseZero(z,L(N(z),h),right(h)),L(neg(eq(z,0)),h))))));
     const next=all(n,()=>cond(N(n),nnat=>cond(commonAt(n),ih=>choose(L(commonAt(n),ih),v,h=>{
       const oldBound=right(h),nv=left(left(h)),pos=right(left(h)),sn=S(n),ns=nextN(n,nnat);
       const t=mul(v,sn),nt=mulN(v,sn,nv,ns),snpos=spec(s('apn3'),n);
       const nzprod=use('.*n=0',[v,sn],nv,ns,pos,snpos);
       const works=all(z,()=>cond(N(z)+'∧'+neg(eq(z,0))+'∧'+le(z,sn),a=>{
         const nz=L(N(z),a),zpos=L(neg(eq(z,0)),a),opts=s('bookLower',nz,nnat,right(a)),goal=z+'∣('+t+')';
         const equal=cond(eq(z,sn),e=>change(rev(e),'#∣('+t+')',
           divides(sn,t,ns,nt,v,nv,nn('.*s',sn,v,ns,nv))));
         const old=cond(le(z,n),b=>{
           const dz=mp(spec(oldBound,z),and(and(nz,zpos),b));
           return choose(from(divDef(z,v,nz,nv,'#q'),dz),'#q',d=>{
             const q='#q',nq=left(d),quo=mul(q,sn),nquo=mulN(q,sn,nq,ns);
             const assoc=rev(use('.*a',[z,q,sn],nz,nq,ns));
             return divides(z,t,nz,nt,quo,nquo,change(right(d),eq(mul(z,quo),mul('#',sn)),assoc));
           });
         });
         return L(goal,opts,equal,old);
       }));
       return E('v',common(sn,'v',z),t,and(and(nt,nzprod),works));
     }))));
     mp(mp(s('apn5',commonAt(n),n),base),next);s('m','bookCommon');
   });
 }
 const nextAssumptions=(x,y)=>N(x)+'∧'+N(y)+'∧'+neg(eq(x,0))+'∧'+neg(eq(x,1));
 function consecutiveSheet(record){
   sheet('比较两次整除得到的商','写 y=x·a 和 y+1=x·b。如果 b≤a，把差补到 b 上就会推出 y+1≤y。如果 a≤b，令 a+d=b，消去等式两边同一个 y，得到 x·d=1。自然数乘积等于 1 时，正因子 x 至多是 1。',()=>{
     const x='x',y='y',y1=add(y,1),absurd=eq(1,0),a='#a',b='#b',d='#delta';
     all(x,()=>all(y,()=>cond(nextAssumptions(x,y),h=>{
       const nx=L(N(x),h),ny=L(N(y),h),pos=L(neg(eq(x,0)),h),nonunit=L(neg(eq(x,1)),h);
       const ny1=addN(y,1,ny,nat(1)),second=x+'∣('+y1+')';
       return cond(x+'∣'+y,first=>{
         const reject=cond(second,later=>choose(from(divDef(x,y,nx,ny,a),first),a,ha=>
           choose(from(divDef(x,y1,nx,ny1,b),later),b,hb=>{
             const na=left(ha),nb=left(hb),xa=right(ha),xb=right(hb);
             const compare=(u,v,nu,nv,h1,zu,eu,ev,run)=>
               choose(from(leDef(u,v,nu,nv,d),h1),d,hh=>{
                 const nd=left(hh),xd=mul(x,d),nxd=mulN(x,d,nx,nd);
                 let relation=use('.*+d',[x,u,d],nx,nu,nd);
                 relation=change(right(hh),eq(mul(x,'#'),add(mul(x,u),xd)),relation);
                 relation=change(eu,eq(mul(x,v),add('#',xd)),relation);
                 relation=change(ev,eq('#',add(zu,xd)),relation);
                 return run(rev(relation),nxd,xd,nd);
               });
             const up=cond(le(a,b),bound=>compare(a,b,na,nb,bound,y,xa,xb,(relation,nxd,xd,nd)=>{
               let equal=change(nn('.+s',y,xd,ny,nxd),eq('#',y1),relation);
               equal=change(nn('.+s',y,1,ny,nat(1)),eq(add(xd,y),'#'),equal);
               const one=use('.+e',[xd,1,y],nxd,nat(1),ny,equal);
               const impossible=cond(eq(d,0),z=>change(use('d*1',[x],nx),eq('#',1),change(z,eq(mul(x,'#'),1),one)));
               const nonzero=L(neg(eq(d,0)),impossible,notEqual(0,1));
               return enumerate(x,nx,1,factorBound(x,d,nx,nd,nonzero,one,1),absurd,(i,e)=>L(absurd,e,i?nonunit:pos));
             }));
             const down=cond(le(b,a),bound=>compare(b,a,nb,na,bound,y1,xb,xa,(relation,nxd,xd)=>{
               const witness=E('#rest',diff(y1,y,'#rest'),xd,and(nxd,relation));
               const before=to(leDef(y1,y,ny1,ny,'#rest'),witness);
               const no=use('.+n<=',[y,0],ny,nat(0));
               return L(absurd,before,change(rev(s('d1')),neg(le(add(y,'#'),y)),no));
             }));
             return L(absurd,nn('.<=|>=',a,b,na,nb),up,down);
           })));
         return L(neg(second),reject,positiveNumeral(1));
       });
     })));
     if(record)s('m','bookConsecutive');
   });
 }
 const primeData=(p,n)=>N(p)+'∧'+neg(eq(p,0))+'∧'+neg(eq(p,1))+'∧Prime('+p+')∧'+p+'∣('+n+')';
 const primeDiv=n=>'∃p:('+primeData('p',n)+')';
 const eligible=(n,k)=>N(n)+'∧'+le(n,k)+'∧'+neg(eq(n,0))+'∧'+neg(eq(n,1));
 const primeBound=k=>'∀m:(('+eligible('m',k)+')→'+primeDiv('m')+')';
 function primeDivisorSheet(){
   sheet('大于 1 的自然数有一个素因子','归纳假设必须覆盖上界以下的每个数。分解合数 m=u·v 后，下一个要处理的是较小的因子 u，它未必正好比 m 少一。若 p 整除 u，把这次的商乘以 v，就能证明 p 也整除 m。',()=>{
     const k='k',m='m',pk=S(k),w='#factor',v='#quot';
     const base=all(m,()=>cond(eligible(m,0),h=>L(primeDiv(m),baseZero(m,L(N(m),h),L(le(m,0),h)),L(neg(eq(m,0)),h))));
     const next=all(k,()=>cond(N(k),nk=>cond(primeBound(k),ih=>all(m,()=>cond(eligible(m,pk),a=>{
       const nm=L(N(m),a),mpos=L(neg(eq(m,0)),a),mnu=L(neg(eq(m,1)),a),bs=L(le(m,pk),a);
       const smaller=cond(le(m,k),b=>mp(spec(ih,m),and(and(and(nm,b),mpos),mnu)));
       const top=cond(eq(m,pk),isTop=>cases('Prime('+m+')',primeDiv(m),isPrime=>{

         // x*1 = x*0+x = 0+x = x
         const rec=nn('d*2',m,0,nm,nat(0)),literal=change(rev(s('d1')),eq(mul(m,'#'),add(mul(m,0),m)),rec);
         let one=change(use('d*1',[m],nm),eq(mul(m,1),add('#',m)),literal);
         one=tr(one,use('.0+',[m],nm),mul(m,1));
         const self=divides(m,m,nm,nm,1,nat(1),one);
         return E('p',primeData('p',m),m,and(and(and(and(nm,mpos),mnu),isPrime),self));
       },composite=>{
         const def=spec(s('dPrime'),m);
         const ex=p.hs.getP(String(def)).ast.nodes[1].nodes[1].nodes[0].toString();
         return choose(L(ex,def,nm,composite),w,hw=>{
           const nw=L(N(w),left(hw)),nonunit=L(neg(eq(w,1)),left(hw)),proper=L(neg(eq(w,m)),left(hw));
           return choose(right(hw),v,hv=>{
             const nv=left(hv),prod=right(hv);
             const nz=(t,other,isLeft)=>{
               const test=cond(eq(t,0),zero=>{
                 const reduced=change(zero,eq(isLeft?mul('#',other):mul(other,'#'),m),prod);
                 return rev(change(isLeft?use('.0*',[other],nv):use('d*1',[other],nw),eq('#',m),reduced));
               });
               return L(neg(eq(t,0)),test,mpos);
             };
             const wpos=nz(w,v,true),vpos=nz(v,w,false);
             const bound=factorBound(w,v,nw,nv,vpos,prod,m);
             const cut=s('bookLower',nw,nk,change(isTop,le(w,'#'),bound));
             const small=L(le(w,k),cut,change(isTop,neg(eq(w,'#')),proper));
             const older=mp(spec(ih,w),and(and(and(nw,small),wpos),nonunit));
             return choose(older,'#prime',hp=>{
               const u='#prime',nu=L(N(u),left(hp));
               const quotient=from(divDef(u,w,nu,nw,'#d'),right(hp));
               return choose(quotient,'#d',hd=>{
                 const d='#d',nd=left(hd),q=mul(d,v),nq=mulN(d,v,nd,nv);
                 const assoc=rev(use('.*a',[u,d,v],nu,nd,nv));
                 const lhs=change(right(hd),eq(mul(u,q),mul('#',v)),assoc);
                 const dividesM=divides(u,m,nu,nm,q,nq,tr(lhs,prod,mul(u,q)));
                 return E('p',primeData('p',m),u,and(left(hp),dividesM));
               });
             });
           });
         });
       }));
       return L(primeDiv(m),s('bookLower',nm,nk,bs),smaller,top);
     })))));
     mp(mp(s('apn5',primeBound(k),k),base),next);s('m','bookPrimeFactor');
   });
 }
 if(line===733||line===757){
   const k=line===733?6:1;
   sheet('五的倍数会经过 '+k+' 吗','先检查 0 和比目标小的五的倍数。再把下一个乘数写成后继，每增加一份 5，乘积就多五个后继。消去目标两边相同的后继后，还会剩下一个后继等于 0 的矛盾。',()=>{
     all('x',()=>cond(N('x'),nx=>fixedMultiplier('x',nx,5,k)));
   });
 }else if(line===774){
   lowerSheet();
   sheet('给 1、2、3 各找一个商','从 z≤3 逐次排到 z=0、1、2、3。题面已经排除了 0。其余三种情况分别把 6、3、2 放在商的位置。',()=>{
     const z='z',goal=z+'∣6';
     all(z,()=>cond(N(z)+'∧'+neg(eq(z,0))+'∧'+le(z,3),h=>{
       const nz=L(N(z),h),bound=L(le(z,3),h),pos=L(neg(eq(z,0)),h);
       return enumerate(z,nz,3,bound,goal,(i,e)=>{
         if(!i)return L(goal,pos,e);
         const j=6/i,w='#quot';
         const witness=E(w,N(w)+'∧'+eq(mul(i,w),6),j,and(nat(j),s('.'+i+'*'+j)));
         return change(rev(e),'#∣6',to(divDef(i,6,nat(i),nat(6),w),witness));
       });
     }));
   });
 }else if(line===770||line===777){
   lowerSheet();
   const k=line===770?2:7;
   for(let i=2;i<k;i++)sheet(i+' 的倍数会跳过 '+k,'乘数不超过 '+Math.floor(k/i)+' 时，逐项算出乘积。再多乘一份 '+i+'，乘积就超过 '+k+'。',()=>{
     all('y',()=>cond(N('y'),ny=>fixedMultiplier('y',ny,i,k)));s('m','bookSkip'+i+'at'+k);
   });
   sheet('由因子的上界逐个排除分解','假设有一个分解 x·y='+k+'，而 x 既不是 1 也不是 '+k+'。商 y 必须非零，把它写成后继，就能看出 x≤'+k+'。逐个代入 x，检查有没有乘积等于 '+k+'。',()=>{
     const def=spec(s('dPrime'),k);
     const claim=p.hs.getP(String(def)).ast.nodes[1].nodes[1].nodes[0].toString();
     const ex=cond(claim,h=>choose(L(claim,h),'#factor',hx=>{
       const x='#factor',nx=L(N(x),left(hx)),n1=L(neg(eq(x,1)),left(hx)),notk=L(neg(eq(x,k)),left(hx));
       return choose(right(hx),'#quot',hy=>{
         const y='#quot',ny=left(hy),prod=right(hy),goal=eq(k,0);
         const by=cond(eq(y,0),h=>change(use('d*1',[x],nx),eq('#',k),change(h,eq(mul(x,'#'),k),prod)));
         const bx=cond(eq(x,0),h=>change(use('.0*',[y],ny),eq('#',k),change(h,eq(mul('#',y),k),prod)));
         const zero=notEqual(0,k),nxp=L(neg(eq(x,0)),bx,zero),nyp=L(neg(eq(y,0)),by,zero);
         const ub=factorBound(x,y,nx,ny,nyp,prod,k),commute=nn('.*s',x,y,nx,ny);
         const reversed=change(commute,eq('#',k),prod);
         return enumerate(x,nx,k,ub,goal,(i,xi)=>{
           if(i===1||i===k||!i)return L(goal,xi,i===1?n1:i===k?notk:nxp);
           const impossible=mp(spec(s('bookSkip'+i+'at'+k),y),ny);
           return L(goal,change(xi,eq(mul(y,'#'),k),reversed),impossible);
         });
       });
     }));
     const denied=L(neg(claim),ex,positiveNumeral(k));
     to(def,and(nat(k),denied));
   });
 }else if(line===775){
   lowerSheet();commonSheet();
   sheet('还原题面中任意的 x','归纳引理处理了自然数 x。题面把 x∈ℕ 放在整除条件内部，所以还要为 x 不属于自然数的情况选一个 y。取 y=1 即可，因为这时整除条件的前提不成立。',()=>{
     const x='x',z='z',y='y',conditions=N(x)+'∧'+N(z)+'∧'+neg(eq(z,0))+'∧'+le(z,x);
     const pred=v=>neg(eq(v,0))+'∧∀z:(('+conditions+')→z∣('+v+'))',goal='∃y:('+pred(y)+')';
     all(x,()=>cases(N(x),goal,nx=>choose(mp(spec(s('bookCommon'),x),nx),'#v',h=>{
       const w='#v',old=right(h),accept=all(z,()=>cond(conditions,a=>
         mp(spec(old,z),L(N(z)+'∧'+neg(eq(z,0))+'∧'+le(z,x),a))));
       return E(y,pred(y),w,and(right(left(h)),accept));
     }),nx=>E(y,pred(y),1,and(positiveNumeral(1),all(z,()=>cond(conditions,a=>L(z+'∣1',nx,a)))))));
   });
 }else if(line===779){
   lowerSheet();consecutiveSheet(false);
 }else if(line===780){
   lowerSheet();commonSheet();consecutiveSheet(true);primeDivisorSheet();
   sheet('让新素因子避开给定范围','给定 x，取前一张表构造的非零公倍数 v。在 v+1 中找一个素因子 p。若 p≤x，公倍数的性质给出 p∣v，可它同时又整除 v+1。相邻整数的引理排除了这种情况，所以 p≥x。',()=>{
     const x='x',v='#v',p0='#prime',goal='∃y:(Prime(y)∧y≥x)';
     all(x,()=>cond(N(x),nx=>choose(mp(spec(s('bookCommon'),x),nx),v,h=>{
       const nv=left(left(h)),pos=right(left(h)),v1=add(v,1),nv1=addN(v,1,nv,nat(1)),succ=addSuccessors(v,nv,1).proof;
       const nonzero=change(rev(succ),neg(eq('#',0)),spec(s('apn3'),v));
       const cannot=cond(eq(v1,1),e=>mp(s('.=Se',v,0),change(s('d1'),eq(S(v),'#'),change(succ,eq('#',1),e))));
       const nonunit=L(neg(eq(v1,1)),cannot,pos),bound=use('.<=i',[v1],nv1);
       const allDivs=mp(spec(s('bookPrimeFactor'),v1),nv1),found=mp(spec(allDivs,v1),and(and(and(nv1,bound),nonzero),nonunit));
       return choose(found,p0,hp=>{
         const np=L(N(p0),left(hp)),pn=L(neg(eq(p0,0)),left(hp)),pu=L(neg(eq(p0,1)),left(hp)),prime=L('Prime('+p0+')',left(hp));
         const reject=cond(le(p0,x),b=>{
           const d=mp(spec(right(h),p0),and(and(np,pn),b));
           return mp(mp(spec(s('bookConsecutive'),p0,v),and(and(and(np,nv),pn),pu)),d);
         });
         const other=L(le(x,p0),nn('.<=|>=',x,p0,nx,np),reject,right(hp));
         return E('y','Prime(y)∧y≥x',p0,and(prime,to(s('d>=',p0,x),other)));
       });
     })));
   });
 }else return null;
 return sheets;
}
