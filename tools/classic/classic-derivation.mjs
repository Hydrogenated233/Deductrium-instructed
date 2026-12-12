import {ASTMgr} from '../../guided/engine/fs/astmgr.js';
import {ASTParser} from '../../guided/engine/fs/astparser.js';
import {RuleParser} from '../../guided/engine/fs/metarule.js';
import {context} from '../fixtures/fs-fixtures.mjs';

const parser=new ASTParser(),ast=new ASTMgr(),ruleParser=new RuleParser();
const text=node=>parser.stringifyTight(node);
function match(pattern,node,vars){
    if(!node)return false;
    if(pattern.type==='replvar'&&pattern.name.startsWith('$')){
        if(!vars.has(pattern.name))vars.set(pattern.name,node);
        return ast.equal(vars.get(pattern.name),node);
    }
    return pattern.type===node.type&&pattern.name===node.name&&
        (pattern.nodes?.length??0)===(node.nodes?.length??0)&&
        (pattern.nodes||[]).every((p,i)=>match(p,node.nodes[i],vars));
}

const negate=node=>({type:'sym',name:'~',nodes:[node]});

// Try a direct derivation before printing a long truth-table proof. Build only
// proof trees here. Every emitted step still goes through the player's kernel.
function directProposition(goal){
    const variables=new Map();
    function propositional(node){
        if(node.type==='replvar'){
            variables.set(node.name,node);
            return true;
        }
        return node.type==='sym'&&['>','<>','&','|','~'].includes(node.name)&&node.nodes.every(propositional);
    }
    if(!propositional(goal)||variables.size>8)return;

    const root={prefix:''};
    const row=(scope,id,refs=[],args=[])=>({scope,id,refs,args});
    let budget=200;
    function search(target,scope,known,splits){
        if(--budget<0)return;
        const facts=new Map(known);
        const add=(formula,proof)=>{
            const key=text(formula);
            if(!facts.has(key))facts.set(key,{formula,proof});
        };
        const lookup=formula=>facts.get(text(formula))?.proof;
        const step=(...args)=>row(scope,...args);
        const branch=(condition,result,depth)=>{
            const inner={parent:scope,condition,prefix:scope.prefix+'c'};
            const assumptions=new Map(facts);
            assumptions.set(text(condition),{formula:condition,proof:{scope:inner,hypothesis:true}});
            const proof=search(result,inner,assumptions,depth);
            if(proof)return {scope,branch:inner,proof};
        };
        function introduce(formula){
            const present=lookup(formula);
            if(present)return present;
            const [left,right]=formula.nodes||[];
            if(formula.name==='&'){
                const a=introduce(left),b=introduce(right);
                if(a&&b)return step('.&',[a,b]);
            }
            if(formula.name==='|'){
                const a=introduce(left);
                if(a)return step('.|1',[a],[right]);
                const b=introduce(right);
                if(b)return step('.|2',[b],[left]);
            }
        }
        let size;
        do{
            size=facts.size;
            for(const {formula,proof} of facts.values()){
                const [a,b]=formula.nodes||[];
                if(formula.name==='&'){
                    add(a,step('.&1',[proof]));
                    add(b,step('.&2',[proof]));
                }else if(formula.name==='>'){
                    const premise=introduce(a);
                    if(premise)add(b,step('mp',[proof,premise]));
                }else if(formula.name==='~'&&a.name==='~'){
                    add(a.nodes[0],step('<.ne',[proof]));
                }
            }
        }while(size<facts.size);

        const direct=introduce(target);
        if(direct)return direct;
        for(const {formula,proof} of facts.values()){
            if(formula.name!=='~')continue;
            const positive=lookup(formula.nodes[0]);
            if(positive)return step('.m',[positive,proof],[target]);
        }
        const [a,b]=target.nodes||[];
        if(target.name==='>')return branch(a,b,splits);
        if(target.name==='<>'){
            const forward=branch(a,b,splits),reverse=branch(b,a,splits);
            if(forward&&reverse)return step('.<>',[forward,reverse]);
        }
        if(target.name==='&'){
            const left=search(a,scope,facts,splits),right=search(b,scope,facts,splits);
            if(left&&right)return step('.&',[left,right]);
        }
        if(target.name==='~'&&a.name==='>'){
            const premise=introduce(a.nodes[0]),opposite=introduce(negate(a.nodes[1]));
            if(premise&&opposite)return step('.>TF',[premise,opposite]);
        }
        if(!splits)return;
        for(const {formula,proof} of facts.values()){
            if(formula.name!=='|')continue;
            const [a,b]=formula.nodes;
            const first=branch(a,target,splits-1),second=first&&branch(b,target,splits-1);
            if(second)return step('mp',[step('.|m',[first,second]),proof]);
        }
        for(const variable of variables.values()){
            const opposite=negate(variable);
            if(lookup(variable)||lookup(opposite))continue;
            const first=branch(variable,target,splits-1),second=first&&branch(opposite,target,splits-1);
            if(second)return step('.m2',[first,second]);
        }
    }
    const proof=search(goal,root,new Map(),2);
    if(!proof)return;
    const positions=new Map(),steps=[];
    function emit(scope,proof){
        if(!positions.has(scope))positions.set(scope,new Map());
        const map=positions.get(scope);
        if(map.has(proof))return map.get(proof);
        if(scope!==proof.scope){
            const input=emit(scope.parent,proof);
            map.set(proof,steps.push([scope.parent.prefix+'<a1',[input],[scope.condition]])-1);
        }else if(proof.branch){
            map.set(proof,emit(proof.branch,proof.proof));
        }else{
            const refs=(proof.refs||[]).map(ref=>emit(scope,ref));
            const conditions=[];
            if(!refs.length)for(let current=scope;current.parent;current=current.parent){
                conditions.unshift(current.condition);
            }
            const id=proof.hypothesis?scope.parent.prefix+'.i':scope.prefix+proof.id;
            map.set(proof,steps.push([id,refs,[...conditions,...(proof.args||[])]])-1);
        }
        return map.get(proof);
    }
    emit(root,proof);
    return steps;
}

// Treat the source library as a collection of proof sketches. Only the clean
// survival system can approve a step or record a lemma for the walkthrough.
export function reconstruct(q,source,packs,sketch,prerequisites=[],prefix=q.sourceLine){
    const target=parser.parse(q.target);
    const hypotheses=q.kind==='d'?target.nodes[0].nodes:[];
    const goal=q.kind==='d'?target.nodes[1].nodes[0]:target;
    const choices=sketch?[{sketch}]:[];
    for(const [name,rule] of sketch?[]:Object.entries(source.deductions)){
        const vars=new Map();
        if(rule.conditions.length===hypotheses.length&&match(rule.conclusion,goal,vars)&&
           rule.conditions.every((p,i)=>match(p,hypotheses[i],vars))&&rule.replaceNames.every(v=>vars.has(v))){
            choices.push({name,rule,vars});
        }
    }
    choices.sort((a,b)=>(a.rule.steps?.length||0)-(b.rule.steps?.length||0));
    for(const {name,rule,vars,sketch} of choices){
        try{
            const gui=context(q,packs),fs=gui.formalSystem,parts=[],aliases=new Map(),visiting=new Set();
            function newPart(title,inputs){
                const s={title,commands:[],results:[]};
                fs.propositions=[];
                for(const formula of inputs){
                    if(!gui.unlockedHyp)throw Error('尚未解锁假设');
                    fs.addHypothese(formula);
                    s.commands.push('hyp '+text(formula));s.results.push(text(fs.propositions.at(-1).value));
                }
                return s;
            }
            function use(part,id,refs,values){
                if(!gui.getDeduction(id))throw Error('未解锁 '+id);
                fs.deduct({deductionIdx:id,conditionIdxs:refs,replaceValues:values});
                part.commands.push(['d',id,...refs,...values.map(text)].join(' '));
                part.results.push(text(fs.propositions.at(-1).value));
            }
            function record(part,id,wanted){
                if(!gui.unlockedMacro)throw Error('尚未解锁录制');
                fs.addMacro(id,'攻略*');
                const result=fs.deductions[id].value;
                if(!ast.equal(result,wanted))throw Error('引理前提或结论不符 '+id);
                gui.addToDeductions(id);
                part.commands.push('m '+id);part.results.push('录得 '+text(result));
                part.statement=text(result);
            }
            // Replay prerequisite worksheets in this exercise's permissions.
            // Their printed macro names then have exactly the user's meaning.
            for(const {alias,recorded,worksheets} of prerequisites){
                for(const sheet of worksheets){
                    fs.propositions=[];
                    for(const line of sheet.commands){
                        const [cmd,name,...args]=line.split(' ');
                        if(cmd==='hyp'&&gui.unlockedHyp)fs.addHypothese(parser.parse(name));
                        else if(cmd==='m'&&gui.unlockedMacro){fs.addMacro(name,'攻略*');gui.addToDeductions(name);}
                        else if(cmd==='d'){
                            const rule=gui.getDeduction(name);
                            if(!rule)throw Error('尚未解锁 '+name);
                            const refs=rule.conditions.length;
                            fs.deduct({deductionIdx:name,conditionIdxs:args.slice(0,refs).map(Number),
                                replaceValues:args.slice(refs).map(a=>parser.parse(a))});
                        }else throw Error('无法录入前置证明 '+line);
                    }
                    parts.push(sheet);
                }
                if(!gui.deductions.includes(recorded))throw Error('前置证明未录下 '+recorded);
                aliases.set(alias,recorded);
            }
            function prepare(id){
                if(gui.getDeduction(id))return id;
                if(aliases.has(id))return aliases.get(id);
                if(visiting.has(id))throw Error('循环调用 '+id);
                visiting.add(id);
                const tokens=source.getDeductionTokens(id);
                if(tokens.length>1&&fs.fastmetarules.includes(tokens[0])){
                    const renamed=ruleParser.stringify((function rename([op,...args]){
                        return args.length?[op,...args.map(rename)]:[op==='#'?'#':prepare(op)];
                    })(tokens));
                    if(gui.getDeduction(renamed)){
                        visiting.delete(id);aliases.set(id,renamed);return renamed;
                    }
                }
                const d=source.deductions[id]||source.generateDeduction(id);
                if(!d?.steps?.length)throw Error('缺少基础规则 '+id);
                const names=d.steps.map(s=>prepare(s.deductionIdx));
                const alias='book'+prefix+'L'+(parts.length+1);
                const part=newPart('引理 '+(parts.length+1),d.conditions);
                let shortened=false;
                if(!d.conditions.length&&d.steps.length>=20){
                    const direct=directProposition(d.conclusion);
                    if(direct?.length&&direct.length<d.steps.length){
                        try{
                            for(const [name,refs,values] of direct)use(part,name,refs,values);
                            shortened=ast.equal(fs.propositions.at(-1)?.value,d.conclusion);
                        }catch{
                            // Some exercises have only a subset of these rules.
                        }
                        if(!shortened){
                            fs.propositions=[];
                            part.commands.length=part.results.length=0;
                        }
                    }
                }
                const localNames=new Map();
                function printableLocal(token){
                    if(!token.includes('##'))return token;
                    const conventional=token.replace(/##(?=[A-Za-z0-9])/g,'#');
                    if(!conventional.includes('##'))return conventional;
                    if(!localNames.has(token))localNames.set(token,'#bookLocal'+(localNames.size+1));
                    return localNames.get(token);
                }
                for(const [i,step] of shortened?[]:d.steps.entries()){
                    const refs=step.conditionIdxs.map(n=>n<0?fs.propositions.length+n:n);
                    const values=step.replaceValues.map(v=>parser.parse(text(v).replace(/#[\w#$]*/g,printableLocal)));
                    use(part,names[i],refs,values);
                }
                record(part,alias,d.value);
                parts.push(part);aliases.set(id,alias);visiting.delete(id);
                return alias;
            }
            const names=sketch?sketch.map(([name])=>prepare(name)):[prepare(name)];
            const part=newPart('完成本题',hypotheses);
            if(sketch){
                for(const [i,[,refs,values]] of sketch.entries())use(part,names[i],refs,values.map(v=>parser.parse(v)));
            }else use(part,names[0],hypotheses.map((_,i)=>i),rule.replaceNames.map(v=>vars.get(v)));
            if(!ast.equal(fs.propositions.at(-1).value,goal))throw Error('末行不符');
            if(q.kind==='d')record(part,'guide'+q.sourceLine,target);
            parts.push(part);
            if(packs.length)part.tools=packs.map(p=>[p]);
            return parts;
        }catch(error){
            if(process.env.TRACE_GUIDE===String(q.sourceLine))console.warn(name,String(error).slice(0,240));
        }
    }
}
