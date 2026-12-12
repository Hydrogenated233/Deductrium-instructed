import {formalConstructions} from './logic/formal-constructions.mjs';
import {typeConstructions} from './types/type-constructions.mjs';

export const constructions=[...formalConstructions,...typeConstructions];
export const constructionKinds={
  unique:'证明唯一存在',witness:'构造满足条件的对象', 'well-defined':'验证定义良好',
  definition:'写出或展开定义',axiom:'引入公理或规则',lemma:'证明可复用的引理',introduction:'随后学习的工具'
};
export const sourceLines=entry=>entry.lines||[entry.line];
export const namesAfterProof=entry=>entry.tools.length>0&&['unique','witness','well-defined'].includes(entry.kind);

export const constructionsByLine=new Map();
for(const entry of constructions){
  for(const line of sourceLines(entry)){
    if(!constructionsByLine.has(line))constructionsByLine.set(line,[]);
    constructionsByLine.get(line).push(entry);
  }
}
