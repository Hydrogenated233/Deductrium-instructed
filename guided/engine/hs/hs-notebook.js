import {HSLayer} from '../v2/hs/main.js';
import {HSParser} from '../v2/hs/core/parser.js';

// Saved rules carry their assumptions in the signature. The rule body is a
// transcript of a single proof. It cannot declare more premises or other rules.
export class BookHSLayer extends HSLayer {
    trustNotebookAxioms(sources,access) {
        this.savedAxioms=new Map();
        this.savedAccess=access;
        for(const raw of sources.split('\n')){
            const match=raw.trim().match(/^([^:]+):\s*ax:\s*([^;]+);?/);
            if(match)this.savedAxioms.set(match[1].trim(),match[2].trim());
        }
    }
    addRules(source, options = {}) {
        if (!options.keepRules) return super.addRules(source,options);
        const rejected=new Map(), parser=new HSParser();
        const lines=source.split('\n').map(raw=>{
            const line=raw.trim().replace(/^\(\d+\)\s*/,'');
            if (!line||/^[{}]/.test(line)||line.startsWith('//')) return raw;
            const colon=line.indexOf(':'), end=line.indexOf(';',colon+1);
            const name=line.slice(0,colon).trim();
            if (options.keepRules.has(name)||colon<1) return raw;
            const rest=line.slice(colon+1).trim();
            if(rest.startsWith('ax:')){
                const aliases=this.hilbertSystem.renamedSysRule;
                const original=[...aliases].find(([,alias])=>alias===name)?.[0]??name;
                let trusted=this.savedAxioms?.get(original);
                if(!trusted&&/^d(?:[1-9][0-9]*|Z[+-]?[0-9]+)$/.test(original)){
                    try{
                        const ast=parser.parse(original,'dname');
                        this.savedAccess?.checkRuleName(ast,this.hilbertSystem);
                        const literal=this.hilbertSystem.getD(ast);
                        if(!literal.error&&!literal.step?.length)trusted=literal.toString();
                    }catch{}
                }
                const claimed=rest.slice(3).replace(/;\s*$/,'').trim();
                let allowed=!!trusted&&claimed==='.';
                if(trusted&&!allowed)try{allowed=parser.parse(trusted,'rule').equal(parser.parse(claimed,'rule'))}catch{}
                const prefix=raw.slice(0,raw.indexOf(':')+1);
                if(allowed)return prefix+'ax:'+trusted+';';
                rejected.set(name,{cause:'这条公理或定义没有相符的解锁记录或定义依据。',cmds:rest});
                return prefix+(claimed==='.'?'⊢?':claimed)+';';
            }
            if(end<0)return raw;
            const body=line.slice(end+1);
            try {
                for (const part of body.split(';').filter(c=>c.trim())) {
                    const cmd=parser.parse(part,'cmd');
                    if (cmd.name==='hyp') throw Error('宏使用的假设和变量条件必须列在 ⊢ 左边。');
                    if (cmd.name==='m') throw Error('一份推导不能在回放中录制另一条规则。');
                }
            } catch (e) {
                rejected.set(name,{cause:e.message||e,cmds:body});
                // An empty body is rejected by the native loader, as are other
                // macros depending on this one. Keep the original text for repair.
                return raw.slice(0,raw.indexOf(';')+1);
            }
            return raw;
        });
        super.addRules(lines.join('\n'),options);
        for (const [name,error] of rejected) {
            const rule=this.hilbertSystem.rules.get(name);
            if(rule?.error)rule.error=error;
        }
    }
}
