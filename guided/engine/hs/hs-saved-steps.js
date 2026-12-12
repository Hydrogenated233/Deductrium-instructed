import {ASTParser} from '../fs/astparser.js';
import {SavesParser} from '../fs/savesparser.js';

const parser=new ASTParser(), codec=new SavesParser(), sessions=new WeakMap();
const print=ast=>parser.stringifyTight(ast);

export function readSavedRule(gui,name){
    const rule=gui.formalSystem.deductions[name];
    if(!rule?.steps?.length)return null;
    const hypotheses=rule.conditions.map(print);
    return {
        hypotheses,conclusion:print(rule.conclusion),length:rule.steps.length,
        step(index){
            const row=rule.steps[index],number=hypotheses.length+index+1;
            return {number,call:row.deductionIdx,arguments:row.replaceValues.map(print),
                premises:row.conditionIdxs.map(i=>i<0?number+i:i+1)};
        }
    };
}

export function savedRuleSnapshot(gui,name){
    const saveGui=Object.create(gui);
    saveGui.getProps=()=>[];
    return {name,fs:codec.serialize(saveGui),rule:gui.formalSystem.deductions[name]};
}

// Render only the open rule, with a small first batch for long proofs.
// Computing intermediate formulae is optional and runs off the UI thread.
export function showSavedSteps(gui,name,host){
    const book=readSavedRule(gui,name);
    if(!book||!host)return;
    sessions.get(host)?.();
    function node(tag,text){
        const element=host.ownerDocument.createElement(tag);
        if(text!==undefined)element.textContent=text;
        return element;
    }
    const panel=node('details'),summary=node('summary',name+' 的存档推导（'+book.length+' 步）');
    panel.className='saved-rule-steps';
    panel.open=true;
    const conclusion=node('p','结论　');
    conclusion.append(node('code',book.conclusion));
    const list=node('ol');
    for(const text of book.hypotheses){
        const row=node('li','假设　');row.append(node('code',text));list.append(row);
    }
    const more=node('button','显示后续步骤'),evaluate=node('button','展开每一步得到的公式');
    const status=node('p');
    status.setAttribute('role','status');
    more.type=evaluate.type='button';
    let count=0,formulae,worker;
    const cells=[];
    function paint(){
        const end=Math.min(count+24,book.length);
        for(;count<end;count++){
            const step=book.step(count),row=node('li');
            row.append(node('code',step.call));
            if(step.premises.length)row.append('　引用第 '+step.premises.join('、')+' 行');
            if(step.arguments.length)row.append('　代入 ',node('code',step.arguments.join('，')));
            const result=node('div');
            if(formulae)result.append(node('code',formulae[count]));
            cells.push(result);row.append(result);list.append(row);
        }
        more.hidden=count===book.length;
    }
    function stop(){
        worker?.terminate();
        worker=null;
        if(!formulae){evaluate.disabled=false;status.textContent=''}
    }
    function failed(reason){
        stop();
        status.textContent='用旧版规则重放这条记录时遇到了问题。'+reason;
    }
    evaluate.onclick=()=>{
        try{
            worker=new Worker(new URL('./hs-saved-steps-worker.js',import.meta.url),{type:'module'});
            worker.onmessage=({data})=>{
                if(data.error){failed(data.error);return}
                formulae=data.formulae;
                for(const [i,cell] of cells.entries())cell.append(node('code',formulae[i]));
                stop();evaluate.hidden=true;status.textContent='按存档步骤得到的末行与这条规则记录的结论一致。';
            };
            worker.onerror=()=>failed('推导读取失败。');
            evaluate.disabled=true;status.textContent='正在按存档中的步骤计算……';
            worker.postMessage(savedRuleSnapshot(gui,name));
        }catch(e){failed(e.message)}
    };
    more.onclick=paint;
    panel.ontoggle=()=>{if(!panel.open)stop()};
    sessions.set(host,stop);
    panel.append(summary,conclusion,list,more,evaluate,status);
    host.hidden=false;
    host.replaceChildren(panel);
    paint();
    summary.focus();
}
