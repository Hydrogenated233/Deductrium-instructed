// Reconstruct an available derivation rather than depending on the player's save.
// Each introduced lemma is recorded in its own empty modern worksheet.
import {translateClassicFormula} from '../../guided/engine/hs/hs-import-classic.js';
import {HSParser} from '../../guided/engine/v2/hs/core/parser.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
const parser=new HSParser(),oldParser=new ASTParser();
const w=value=>parser.parse(translateClassicFormula(value),'wff');
const names={'d&':'d/\\','d|':'d\\/','dE':'d\\e','d<':'d\\c','dPow':'dpow','aExt':'aext','aPair':'apair','aSep':'asep','aUnion':'aunion'};
function bind(p,v,vars){
 if(p.isReplvar()){
   if(vars.has(p.name))return vars.get(p.name).equal(v);
   vars.set(p.name,v);return true;
 }
 return p.name===v.name&&p.nodes.length===v.nodes.length&&p.nodes.every((n,i)=>bind(n,v.nodes[i],vars));
}
function invocation(r,conditions,conclusion,refs){
 const vars=new Map();
 if(r.error||conditions.length!==r.conditions.length||!bind(r.conclusion,conclusion,vars)||!r.conditions.every((v,i)=>bind(v,conditions[i],vars)))return;
 const values=r.replaceNames.map(([v])=>vars.get(v)?.toString());
 if(values.includes(undefined))return;
 return [r.name.name,...refs,...values].join(' ');
}
export function oldPlanner(legacy){
 const fs=legacy.formalSystem,patterns=[];
 for(const [name,r] of Object.entries(fs.deductions)){
   if(!r.steps?.length)continue;
   try{patterns.push({name,conclusion:w(r.conclusion),conditions:r.conditions.map(w),len:r.steps.length});}catch{}
 }
 return function(q,goal,L,validate){
   const n=q.sourceLine,hs=L.hilbertSystem;
   const rule=goal.includes('⊢'),nodes=rule?parser.parse(goal,'rule').nodes:[parser.parse(goal,'wff')];
   const inputs=nodes.slice(0,-1),target=nodes.at(-1);
   if(inputs.some(x=>x.toString().startsWith('#')))return;
   const matches=[];
   for(const r of patterns){
     const vars=new Map();
     if(r.conditions.length===inputs.length&&bind(r.conclusion,target,vars)&&r.conditions.every((c,i)=>bind(c,inputs[i],vars)))matches.push(r);
   }
   matches.sort((a,b)=>a.len-b.len);
   // The old tautology prover builds an actual proof over the signed atoms.
   // Compile its generated / conditional macros one level at a time.
   if(n<=301&&n>=80){
     try{
       let formula=oldParser.parse(q.target);
       if(rule){const [a,b]=formula.nodes;formula=a.nodes.reduceRight((out,h)=>({type:'sym',name:'>',nodes:[h,out]}),b.nodes[0]);}
       const name='guideTruth'+n;
       fs.metaCompleteTheorem(formula,name,'攻略*');matches.push({name,propositional:true});
     }catch{}
   }
   for(const candidate of matches){
     const sheets=[],aliases=new Map(),active=new Set();let total=0;
     const created=[];
     try{
       function compile(name){
         if(aliases.has(name))return aliases.get(name);
         if(active.has(name)||total>15000||sheets.length>160)throw Error('展开步骤过长');
         active.add(name);
         const r=fs.deductions[name]||fs.generateDeduction(name);
         if(!r?.steps?.length)throw Error('缺少可展开规则 '+name);
         const saved=fs.propositions;fs.propositions=[];
         let rows;
         try{fs.expandMacroWithDefaultValue(name);rows=fs.propositions;}finally{fs.propositions=saved;}
         const ctx=hs.saveContext();hs.loadContext(hs.createEmptyContext());
         const commands=[],forms=[];
         try{
           for(const p of rows){
             const want=w(p.value),f=p.from;let text;
             if(!f)text='hyp '+want;
             else{
               const refs=f.conditionIdxs.map(i=>i+1),conditions=f.conditionIdxs.map(i=>forms[i]);
               const original=f.deductionIdx,alias=aliases.get(original)||names[original]||original;
               try{
                 const dn=parser.parse(alias,'dname');L.survivalAccess.checkRuleName(dn,hs);
                 const d=hs.getD(dn);
                 text=invocation(d,conditions,want,refs);
                 if(text)text=alias+text.slice(d.name.name.length);
               }catch{}
               if(!text){
                 const child=compile(original);
                 text=invocation(hs.rules.get(child),conditions,want,refs);
               }
               if(!text)throw Error('调用签名不同 '+original);
             }
             hs.fromCmd([parser.parse(text,'cmd')]);
             if(!hs.getP('-1').ast.equal(want))throw Error('公式不同');
             forms.push(want);commands.push(text);total++;
           }
           const alias='worked'+n+'r'+(sheets.length+1);
           hs.m(alias);created.push(alias);
           commands.push('m '+alias);aliases.set(name,alias);
           const statement=hs.rules.get(alias).toString();
           sheets.push({title:'引理 '+(sheets.length+1),why:'本段证明 '+statement,commands});
           return alias;
         }finally{hs.loadContext(ctx);active.delete(name);}
       }
       const name=compile(candidate.name),r=hs.rules.get(name);
       const refs=inputs.map((_,i)=>i+1),hyp=inputs.map(t=>'hyp '+t);
       const commands=[...hyp];
       if(candidate.propositional){
         const chain=parser.parse([...inputs,target].map(f=>'('+f+')').join('→'),'wff');
         commands.push(invocation(r,[],chain,[]));
         for(let i=0;i<inputs.length;i++)commands.push('mp '+(inputs.length+i+1)+' '+(i+1));
       }else commands.push(invocation(r,inputs,target,refs));
       if(commands.includes(undefined))throw Error('结论不同');
       if(rule)commands.push('m result'+n);
       sheets.push({title:'完成本题',why:'',commands});
       validate(sheets);return sheets;
     }catch{}finally{for(const k of created)hs.rules.delete(k);}
   }
 };
}

