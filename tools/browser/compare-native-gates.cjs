const assert=require('node:assert/strict');

// Compare the real native world.onPassGate callback and the guided check RPC.
// Both workspaces start from the same export, use the same native rule names,
// and receive keystrokes through their normal input listener.
module.exports=async function compareNativeGates({frame,rpc,originalRoundTrip}){
    await rpc('select',{id:'.i'});
    await rpc('select',{id:'ttrue'});
    await rpc('select',{id:':=Fin'});
    await rpc('select',{id:'aa'});
    await originalRoundTrip(await rpc('export'),async original=>{
        const gates=async(id,expected)=>{
            const upstream=await original.evaluate(id=>{
                const world=nativeGame.hyperGui.world;
                const block=world.getBlock(id);
                // A previously dismantled tile keeps the original gate text
                // with a status suffix; recheck a copy for each scenario.
                const tile={...block,type:2,text:block.text.split('\n （此门已拆除）')[0]};
                return world.onPassGate(id,tile,world.getNamedBlockHash(id));
            },id);
            assert.equal(upstream,expected,'original gate '+id);
            assert.equal(await rpc('check',{id}),upstream,'guided gate '+id);
        };
        const table=frame,input=table.locator('#action-input');
        const send=async(lines,classic)=>{
            for(const cmd of lines){await input.fill(cmd);await table.locator('#classic-execute').click();}
            await original.locator('#action-input').evaluate((el,tokens)=>{
                for(const token of tokens){el.value=token;el.dispatchEvent(new KeyboardEvent('keydown',{key:'Enter',bubbles:true}));}
            },classic);
        };
        const proof=(A)=>['a1 '+A+' '+A+'>'+A,'a1 '+A+' '+A,'a2 '+A+' '+A+'→'+A+' '+A,'mp 2 0','mp 3 1'];
        const oldProof=(a)=>['a1',a,a+'>'+a,'a1',a,a,'a2',a,a+'>'+a,a,'mp','2','0','mp','3','1'];
        await send(['clear'],['clear']);await gates('aa',false);
        await send(proof('a'),oldProof('a'));await gates('aa',true);
        const root=await rpc('draft');
        const normal=await rpc('export');
        await send(['clear','hyp a>a','$'],['clear','hyp','a>a','$']);await gates('aa',false);
        await rpc('resumeDraft',{draft:root});
        assert.deepEqual((await rpc('draft')).proof,root.proof);
        const {LegacyCodec}=await import('../../guided/engine/legacy-codec.js');
        const nativeFS=new LegacyCodec('survival').deserializeStr(normal).split('-(=)-')[2];
        assert.equal(JSON.parse(nativeFS)[6].length,5);
        await rpc('select',{id:'.i'});await gates('.i',false);
        await send(['clear',...proof('$0'),'m IdentitySchema'],['clear',...oldProof('$0'),'m','IdentitySchema']);await gates('.i',true);
        const enter=async(text,replace=false)=>{
            for(const side of [frame,original])await side.evaluate(({text,replace})=>{
                if(!replace)document.getElementById('add-btn').click();
                const row=[...document.querySelectorAll('#inhabit-list :is(.type-source,input)')].at(-1);
                row.value=text;row.onblur({updateDefs:true});
            },{text,replace});
        };
        await rpc('select',{id:'ttrue'});await gates('ttrue',false);
        await enter('true');await gates('ttrue',true);
        await rpc('select',{id:':=Fin'});await gates(':=Fin',false);
        await enter('Fin := Ln:nat.True');await gates(':=Fin',false);
        // The definition puzzle compares computed values. This unused argument
        // remains unresolved in both UIs, but the reductions for Fin erase it.
        await enter('Fin := (Lu:False.ind_nat (Lx:nat.U) False (Lx:nat.La:U.a+True)) _',true);
        for(const side of [frame,original])assert(await side.locator('#inhabit-list :is(.type-source,input)').last().evaluate(e=>e.parentElement.classList.contains('infering')));
        await gates(':=Fin',true);
        await enter('Fin := Ln:nat.True',true);await gates(':=Fin',false);
        await enter('Fin := ind_nat (Lx:nat.U) False (Lx:nat.La:U.a+True)',true);await gates(':=Fin',true);
        await enter('',true);await gates(':=Fin',false);
    },true);
    console.log('PASS: actual upstream and guided gate decisions for p, d, t, t:=, including macro inspection');
};
