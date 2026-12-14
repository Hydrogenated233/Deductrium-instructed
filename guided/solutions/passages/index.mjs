import logic from './logic.mjs';
import sets from './sets.mjs';
import arithmetic from './arithmetic.mjs';
import integers from './integers.mjs';
import choice from './choice.mjs';
import types from './types.mjs';
import numbers from './numbers.mjs';
import {numberPassages} from '../number-reading.mjs';

// Keys refer to the continuous guide, after dropping reused tables and definitions.
// A passage never starts a new workbench. Its index counts commands (including m).
export const readings={
    ...logic,...sets,...choice,...arithmetic,...integers,...types,...numbers,
    '1732.0':[
        [0,'从筛选条件读出性质 P','把 #nf($0,x) 记作 P(z)。x 是容纳所有解的集合，# 是筛出的集合。由 z∈# 得到 z∈x 且 P(z)，p14 取出后一项。'],
        [15,'证明满足 P 的元素一个也不会漏','题设给出 P(z)→z∈x。p21 把 z∈x 和 P(z) 合起来，恰好能用筛选条件的反方向推出 z∈#。p25 合并两个方向。'],
        [27,'把分离公理中的存在与合取写出来','先认出 ∃# 的展开式，再把两个相反方向的蕴含合成一对。外面的量词保持不动，p34 记下整个改写。'],
        [35,'把成员条件写成双向蕴含','左边始终是 z∈#。右边先还原为 z∈x 且 P(z)，再把两个方向合写成 ↔。p49 调用分离公理，p52 得到筛选结果的存在性。'],
        [53,'先用筛出的集合，再用题设的大集合','p53 接上 p26 和 p52，得到只要 x 容纳全部解，就存在恰好收齐它们的集合。p54 用掉题设，p55 去掉不再需要的外层量词。'],
        [57,'用外延性证明唯一','按 dE! 展开目标。若两个集合都满足成员条件，p68 就能经由同一个 P(z) 把两边的成员资格连起来。用外延性得相等，再与 p56 的存在性合并。']
    ]
};

export function passages(line,index,part){
    return sheetPassages(line+'.'+index,part);
}

export function sheetPassages(key,part){
    const notes=readings[key];
    const stages=numberPassages(part);
    if(!notes)return stages??part.groups??[];
    const groups=notes.map(([start,title,why])=>({start,title,why}));
    return stages?[...stages,...groups].sort((a,b)=>a.start-b.start):groups;
}

// The command ordinal and the displayed proposition number can differ. A
// recording has no proposition number, and the next row starts again at p0.
export function passageRanges(part,formal,notes){
    let row=formal?0:1;
    return notes.map(({start,title,why},i)=>{
        const end=notes[i+1]?.start??part.commands.length,firstRow=row;
        const spans=[];
        let first=row;
        for(let j=start;j<end;j++){
            if(formal&&part.commands[j].startsWith('m ')){
                if(row>first)spans.push([first,row-1]);
                first=row=0;
            }else row++;
        }
        if(row>first)spans.push([first,row-1]);
        const label=n=>formal?'p'+n:String(n);
        const rows=spans.map(([a,b])=>a===b?label(a):label(a)+'–'+label(b)).join('、');
        const range=formal?rows||'录制':'第 '+rows+' 行';
        return {start,end,firstRow,range,title,why};
    });
}
