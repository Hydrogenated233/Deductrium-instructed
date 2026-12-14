// Exercise the actual command bar in an empty browser workbench. Record
// incompatible examples in a separate 1.0 page, without using a saved game.
import {readFile} from 'node:fs/promises';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
const {chromium}=createRequire(import.meta.url)(process.env.PLAYWRIGHT_PACKAGE||'playwright');
const root=new URL('../../',import.meta.url);
const html=(await readFile(new URL('guided/workbench.html',root),'utf8'))
    .replace('<script type="module" src="engine/bridge.js"></script>','');
const browser=await chromium.launch();
async function workbench(base,creative=true){
    const page=await browser.newPage();
    await page.route('http://fs-commands.test/**',route=>{
        const path=new URL(route.request().url()).pathname;
        if(path==='/')return route.fulfill({body:html,contentType:'text/html;charset=utf-8'});
        if(!path.startsWith('/'+base+'/')||!path.endsWith('.js'))return route.fulfill({status:404,body:''});
        return route.fulfill({path:fileURLToPath(new URL('.'+path,root)),contentType:'text/javascript;charset=utf-8'});
    });
    await page.goto('http://fs-commands.test/');
    await page.evaluate(async ({base,creative})=>{
        const {FSGui}=await import('/'+base+'/fs/gui.js');
        if(base.startsWith('original/'))(await import('/'+base+'/lang.js')).langMgr.lang='zh';
        const el=id=>document.getElementById(id);
        const gui=new FSGui(el('prop-list'),el('deduct-list'),el('meta-list'),el('sysfn-list'),
            el('action-input'),el('hint'),null,[],creative,true);
        const {formalSystem:fs,cmd,actionInput:input}=gui;
        const send=line=>{input.value=line;cmd.actionInputKeydown({key:'Enter'})};
        const check=(ok,msg)=>{if(!ok)throw Error(msg+' / '+gui.hintText.innerText)};
        const last=()=>cmd.astparser.stringifyTight(fs.propositions.at(-1).value);
        Object.assign(window,{bench:{fs,cmd,gui,input,send,check,last}});
    },{base,creative});
    return page;
}
const guided='guided/engine',baseline='original/deductrium-20261212/deductrium-main/js';
try{
    {
        const page=await workbench(guided);
        await page.evaluate(()=>{
            const {fs,gui,cmd,send,check,last}=window.bench;
            send('d a1 A B');send('m s');send('meta idt s');send('d s');
            const before=JSON.stringify(fs.deductions['<s'].steps);
            check(!cmd.runProofLine('  rename s t bad'),'rename inside pasted proof');
            check(JSON.stringify(fs.deductions['<s'].steps)===before,'failed paste changed a shared proof');
            send('rename s t');
            check(gui.deductions.includes('<t')&&!gui.deductions.includes('<s'),'standalone derived rule list');
            check(cmd.lastDeduction==='t'&&fs.deductions['<t'].steps[0].deductionIdx==='t','standalone references');
            send('d .');
            check(fs.propositions.length===2&&last()==='A>(B>A)','repeat renamed rule');
        });
        await page.close();
    }
    for(const rights of ['qQR','qQRv','qQ','qR']){
        const page=await workbench(guided,false);
        await page.evaluate(rights=>{
            const {fs,cmd,gui,input,send,check,last}=window.bench;
            fs.fastmetarules=rights;
            const expected=rights.includes('R')?'0.1r={x@Q|((x<=0.1)&~(x=0.1))}':'0.1=Q((+1,+10))';
            for(const text of ['vd0.1','d vd0.1','d d0.1']){
                input.value=text;
                input.dispatchEvent(new Event('input'));
                check(document.querySelector('#autocomplete-list li')?.textContent.includes(expected),rights+' '+text);
                cmd.actionInputKeydown({key:'Escape'});
                check(!fs.deductions['d0.1']&&!fs.parsedRules.has('d0.1'),'canceled literal');
            }
            send('d vd0.1 x');
            check(last()==='(Vx:('+expected+'))','quantified literal');
            send('d d0.1');
            check(last()===expected,'literal after preview');
            fs.fastmetarules='';
            check(!gui.getDeduction('vd0.1'),'cached rule needs permission');
        },rights);
        await page.close();
    }
    for(const [first,define,symbols,key] of [
        ['d a6 A foo','meta c foo x x=x','consts','dcfoo'],
        ['hyp foo(x) $','meta f foo x y y=x','fns','dffoo'],
        ['hyp foo(x)=x $','meta prd foo x x=x','verbs','dvfoo']
    ]){
        const page=await workbench(guided);
        await page.evaluate(async({first,define,symbols,key})=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {FormalSystem}=await import('/guided/engine/fs/formalsystem.js');
            const {fs,gui,send,check,last}=window.bench;
            const sheets=new ClassicSheets(gui,null,()=>{});
            send(first);
            const formula=last();
            const absent=()=>check(!fs[symbols].has('foo')&&!fs.deductions[key]&&!gui.deductions.includes(key),'conflict '+key);
            send(define);absent();
            sheets.add();send(define);absent();
            check(/推理表 1」.*p0/.test(gui.hintText.innerText)&&!fs.propositions.length,'failed to locate other sheet');
            sheets.switchTo(0);check(last()===formula,'prior proof changed');
            send('clear');sheets.switchTo(1);send(define);
            const other=new FormalSystem();
            check(fs.deductions[key]&&gui.deductions.includes(key)&&fs.assert[symbols].has('foo')&&
                !other.assert[symbols].has('foo'),'independent signatures '+key);
            send(first);
            check(!fs.propositions.length,'symbol lookup switched to another workspace');
        },{first,define,symbols,key});
        await page.close();
    }
    for(const extra of [false,true]){
        const source=await workbench(baseline);
        const macro=await source.evaluate(extra=>{
            const {fs,cmd,send}=window.bench;
            send('hyp x@Q $');send('d dQ2R 0');
            if(extra)send('d .=s 1');
            send('m s1');
            return cmd.savesParser.serializeDeduction(fs.deductions.s1);
        },extra);
        await source.close();
        const page=await workbench(guided);
        await page.evaluate(macro=>{
            const {fs,gui,cmd,send,check}=window.bench;
            cmd.savesParser.deserializeDeduction('s1',fs,macro);
            gui.deductions.push('s1');
            const reject=line=>{
                const rows=fs.propositions,before=JSON.stringify(rows),rights=fs.fastmetarules;
                send(line);
                check(gui.hintText.innerText.includes('展开定理出错'),line);
                check(fs.propositions===rows&&before===JSON.stringify(rows)&&rights===fs.fastmetarules,'changed state');
            };
            reject('inln s1');
            send('hyp x@Q $');send('d s1 0');send('d .=s 1');
            check(fs.propositions.length===3,'stored conclusion');
            reject('inln 1');
        },macro);
        await page.close();
    }
    const page=await workbench(guided);
    await page.evaluate(()=>{
        const {fs,send,check,last}=window.bench;
        ['hyp A $','d .i A','d mp 1 0','d mp 1 2','inln p1'].forEach(send);
        const rows=fs.propositions;
        check(rows.length===8&&last()==='A','expanded proof');
        check(JSON.stringify(rows.slice(6).map(r=>r.from.conditionIdxs))==='[[5,0],[5,6]]','references');
        fs.removePropositions();
        for(const row of rows){
            if(row.from)fs.deduct(row.from);
            else fs.addHypothese(row.value);
            check(last()===window.bench.cmd.astparser.stringifyTight(row.value),'replay');
        }
        send('clear');send('inln .=s');
        check(fs.propositions.length===5&&last()==='$1=$0','named expansion');
        send('clear');fs.fastmetarules='cvuqe><:#zZQR';
        send('d .1*1');send('inln 0');
        check(fs.propositions.length===8&&last()==='(1*1)=1','expand multiplication');
    });

    {
        const page=await workbench(guided);
        await page.evaluate(async()=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {gui,fs,cmd,check,send,input,last}=window.bench;
            const sheets=new ClassicSheets(gui,null,()=>{});
            const q={kind:'d',id:'idt',target:'($0>($1>$2))⊢(($0>$1)>($0>$2))'};
            const cancel=()=>{for(let i=0;i<4&&cmd.cmdBuffer.length;i++)cmd.actionInputKeydown({key:'Escape'})};
            const absent=()=>check(!fs.deductions['<a2']&&!sheets.check(q),'temporary rule reached the gate');
            for(const command of ['d <a2','<a2','entr <a2','d <a2 999','meta q <a2','meta cmt <a2 mp','meta cmt <a2 <a1']){
                const signature=()=>JSON.stringify([Object.keys(fs.deductions),[...fs.parsedRules],gui.deductions,fs.fastmetarules]);
                const before=signature();
                send(command);absent();cancel();absent();
                check(signature()===before,'uncommitted command '+command);
            }
            send("d a6 x'=x'");
            const preview=text=>{
                input.value=text;
                input.dispatchEvent(new Event('input'));
                return document.querySelector('#autocomplete-list').textContent.includes('结论预览');
            };
            check(preview("y`")&&!preview("x`"),'free-variable preview');
            send("x`");check(!fs.propositions.length&&gui.hintText.innerText.includes('自由出现'),'capture');
            cancel();
            send('meta idt a2');
            check(gui.deductions.includes('<a2')&&sheets.check(q),'committed metarule');
            send('clear');send('d .4+3');send('inln p0');
            check(fs.propositions.length===9&&last()==='(4+3)=7','generated addition');
            send('clear');send('d vv.2*1 x y');send('inln p0');
            check(fs.propositions.length===8&&last().includes('(2*1)=2'),'quantified multiplication');
        });
        await page.close();
    }
    {
        const page=await workbench(guided);
        await page.evaluate(()=>{
            const {send,check,fs}=window.bench;
            send('midt a1 clear va1 x A B <a1 0 C');
            check(fs.propositions.length===2,'stale queued rule after clear');
            check(fs.propositions[0].from.deductionIdx==='va1'&&fs.propositions[1].from.conditionIdxs[0]===0,
                'reference to the new table');
            const {gui,cmd}=window.bench;
            send('mdt mp clear va1 x A B');
            check(fs.propositions.length===2&&gui.hintText.innerText.includes('错误'),'failed metarule before clear');
            send('va1 x=x A B va1 x A B');
            check(cmd.cmdBuffer.at(-1)==='## error'&&!gui.hintText.innerText.includes('undefined'),
                'tokens appended to a failed deduction');
            send('d a1 A B');
            check(fs.propositions.length===3,'fresh line after rejection');
        });
        await page.close();
    }
    {
        const page=await workbench(guided);
        await page.evaluate(async()=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {gui,fs,cmd,check,send,input,last}=window.bench;
            const sheets=new ClassicSheets(gui,null,()=>{});
            const original=()=>JSON.stringify([sheets.rows(),Object.keys(fs.deductions),gui.deductions,[...fs.consts]]);
            const esc=()=>cmd.actionInputKeydown({key:'Escape'});
            send('d .i a');
            const before=original();
            const target={kind:'p',id:'view',target:'a>(a>a)'};
            send('entr p0');
            check(gui.displayProps().length===5&&gui.getProps().length===1&&!sheets.check(target),'inspection leaked');
            send('doesNotExist');
            check(original()===before&&gui.displayProps().length===5,'nested failure');
            esc();esc();
            check(!cmd.cmdBuffer.length&&gui.displayProps()===fs.propositions&&original()===before,'view exit');
            for(const rejected of ['entr p0','d a1 c','d a1 c c extra','meta c foo x x=x extra','m test extra']){
                send(rejected+'\nd a1 c c');
                check(input.value.startsWith(rejected)&&original()===before&&!sheets.check(target),'batch rollback '+rejected);
            }
            send('d a1 b c\nd a1 c');
            check(fs.propositions.length===2&&input.value==='d a1 c','lost completed prefix');
            send('d a1 A B\nd vd27 x extra');
            const prefix=original();
            send(input.value);
            check(original()===prefix&&!fs.deductions.vd27,'retry after the last batch line');
            esc();
            send('clear');send('hyp A $');send('d <a1');
            cmd.onClickSubAst('p0','A');
            check(!fs.deductions['<a1'],'pointing at a premise published an unfinished step');
            send('B');
            check(last()==='B>A','clicked premise');
            send('clear');send('d .i a');send('d .i b');send('d mp 1');
            sheets.save();
            sheets.add();send('d a1 C D');sheets.switchTo(0);
            check(input.value==='d mp 1'&&cmd.lastDeduction==='.i','sheet command lost');
            esc();send('d . c');check(last()==='c>c','wrong repeat');
            send('clear');send('d a1 a a');send('m test');send('d test');
            const draft=sheets.captureDraft();
            send('clear');send('del test');send('d a1 b b');send('m test');send('d test');
            const prior=original(),snapshot=JSON.stringify(draft);
            let why='';
            try{sheets.resumeDraft(draft)}catch(error){why=error.message}
            check(why.includes('p0')&&original()===prior&&snapshot===JSON.stringify(draft),'stale same-name macro');
            send('clear');send('del test');send('d a1 a a');send('m test');
            sheets.resumeDraft(draft);
            check(sheets.check(target),'identical macro was not restorable');
            send('clear');send('d .i A');send('clear');send('inln .');
            check(fs.propositions.length===5,'inline repeat');
            send('clear');send('meta');cmd.onClickSubAst('mq','');send('a1');
            check(gui.deductions.includes('va1'),'meta prefix point selection');
            send('d a1 A 0');cmd.onClickSubAst('mp','');
            check(cmd.cmdBuffer.join(' ')==='d mp','rule selection after a rejected input');
        });
        await page.close();
    }
    {
        const page=await workbench(guided);
        await page.evaluate(async()=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {gui,send,check}=window.bench;
            const sheet=(name,rows)=>({name,rows,input:'',id:name});
            const invalid=[sheet('wrong',[['a>a',['a1',[],['a','a']]]]),sheet('broken',[['(',null]])];
            const saved={classic:{index:2,sheets:[...invalid,sheet('valid',[])]}};
            const tables=new ClassicSheets(gui,saved,()=>{});
            const target={kind:'p',id:'identity',target:'a>a'};
            for(const i of [0,1]){
                tables.switchTo(i);
                check(tables.current===2&&!tables.check(target),'unverified saved proof');
                check(JSON.stringify(tables.save().classic.sheets[i])===JSON.stringify(invalid[i]),'overwrote failed import');
            }
            send('d .i a');check(tables.check(target),'valid table disabled');
        });
        await page.close();
    }
    {
        const page=await workbench(guided);
        await page.evaluate(async()=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {SavesParser}=await import('/guided/engine/fs/savesparser.js');
            const {gui,send,check,cmd}=window.bench;
            const codec=new SavesParser(true);
            send('d d0.1');send('m smallTest');send('d smallTest');
            const expected=cmd.astparser.stringifyTight(gui.getProps()[0].value);
            const saved=codec.serialize(gui);
            gui.skipRendering=true;
            codec.deserialize(gui,saved);
            new ClassicSheets(gui,null,()=>{});
            send('inln 0');send('d d0.1');
            check(expected.startsWith('0.1r')&&gui.getProps().length===2&&
                gui.getProps().every(row=>cmd.astparser.stringifyTight(row.value)===expected),'decimal meaning on restore');
        });
        await page.close();
    }
    {
        // Real save parser, no formula lookup or search index between restore and grading.
        const page=await workbench(guided);
        await page.evaluate(async()=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {SavesParser}=await import('/guided/engine/fs/savesparser.js');
            const {gui,fs,cmd,check,send}=window.bench;
            const codec=new SavesParser(true);
            send('meta idt a2');
            const saved=codec.serialize(gui);
            gui.skipRendering=true;
            codec.deserialize(gui,saved);
            const sheets=new ClassicSheets(gui,null,()=>{});
            check(sheets.check({kind:'d',id:'restored',target:'($0>($1>$2))⊢(($0>$1)>($0>$2))'}),'restored rule');
            const system=gui.formalSystem;
            system.fastmetarules='c';
            send('meta cdt a7');
            const helper=system.deductions['<a1'];
            check(helper&&!sheets.check({kind:'d',id:'hidden',target:cmd.astparser.stringifyTight(helper.value)}),'locked helper');
        });
        await page.close();
    }
    {
        const page=await workbench(guided,false);
        await page.evaluate(async()=>{
            const {ClassicSheets}=await import('/guided/engine/classic-sheets.js');
            const {gui,fs,check,send,last}=window.bench;
            const sheets=new ClassicSheets(gui,null,()=>{});
            let refused=false;
            try{sheets.resumeDraft({rows:[['a',null]]})}catch{refused=true}
            check(refused&&!fs.propositions.length,'hypothesis privilege');
            gui.unlockedMacro=true;fs.fastmetarules='#';
            send('inln .0+0');
            const expanded=sheets.captureDraft();
            send('clear');
            const fake=structuredClone(expanded);
            fake.rows[0][0]='a>a';
            let stale=false;
            try{sheets.resumeDraft(fake)}catch{stale=true}
            check(stale&&!fs.propositions.length,'forged expansion');
            sheets.resumeDraft(expanded);
            send('m f0');send('d f0');
            check(last()==='(0+0)=0'&&fs.fastmetarules==='#','recording inline proof');
            check(!gui.lookupRule(':apn1,<d+1'),'unauthorized helper after expansion');
        });
        await page.close();
    }
    for(const split of [true,false]){
        const page=await workbench(guided);
        await page.evaluate(split=>{
            const {send,fs,check,last}=window.bench;
            send('hyp A>(B>C) $');
            if(split){send('d <a2');send('0');}
            else send('d <a2 0');
            check(fs.deductions['<a2']&&last()==='(A>B)>(A>C)','completed quick rule');
        },split);
        await page.close();
    }
    console.log('补全权限、取消命令、反引号、验题、展开回滚和算术宏通过。');
}finally{await browser.close()}
