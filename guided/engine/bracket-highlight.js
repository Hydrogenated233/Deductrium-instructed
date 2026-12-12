const closing=new Map([['(',')'],['[',']'],['{','}'],['⟦','⟧']]);

export function fitBracketOverlay(input,pre){
    // Exclude the textarea's native scrollbar so wrapping agrees at every width.
    pre.style.width=input.clientWidth+'px';
    pre.style.height=input.clientHeight+'px';
}

// All offsets are UTF-16 offsets in the textarea, including whitespace and
// aliases exactly as typed. Building the index only on edits keeps caret moves cheap.
function paint(pre,text,tokens,lineScoped){
    const brackets=[],stack=[],content=document.createDocumentFragment();
    function appendText(chunk,style){
        if(!chunk)return;
        if(!style){content.append(chunk);return;}
        const span=document.createElement('span');
        span.className=style;span.textContent=chunk;content.append(span);
    }
    function appendRange(start,end,style){
        const value=text.slice(start,end);
        let from=0;
        for(const match of value.matchAll(/[()[\]{}⟦⟧\n]/gu)){
            const char=match[0],at=match.index;
            if(char==='\n'){
                if(lineScoped)stack.length=0;
                continue;
            }
            appendText(value.slice(from,at),style);
            from=at+1;
            const node=document.createElement('span');
            const bracket={node,offset:start+at,partner:null,end:closing.get(char)};
            if(bracket.end){
                stack.push(bracket);
            }else{
                const opening=stack.pop();
                if(opening?.end===char){
                    opening.partner=bracket;bracket.partner=opening;
                }
            }
            node.textContent=char;content.append(node);
            brackets.push(bracket);
        }
        appendText(value.slice(from),style);
    }
    let cursor=0;
    for(const token of tokens){
        if(cursor<token.start)appendRange(cursor,token.start);
        appendRange(token.start,token.end,token.className);
        cursor=token.end;
    }
    if(cursor<text.length)appendRange(cursor,text.length);
    pre.replaceChildren(content);
    // Cache the innermost complete pair in each gap between consecutive
    // brackets. An unfinished opener must not hide a complete pair around it.
    const nested=[];
    for(const bracket of brackets){
        if(bracket.partner){
            if(bracket.end)nested.push(bracket);
            else nested.pop();
        }
        bracket.insideAfter=nested.at(-1);
    }
    return brackets;
}

function bracketAtCaret(brackets,caret){
    let start=0,end=brackets.length;
    while(start<end){
        const middle=Math.floor((start+end)/2);
        if(brackets[middle].offset<caret)start=middle+1;
        else end=middle;
    }
    const left=brackets[start-1],right=brackets[start];
    if(left?.offset===caret-1)return left;
    if(right?.offset===caret)return right;
    return left?.insideAfter;
}

export function attachBracketHighlight(source,{overlayClass,tokens,layout,lineScoped=false}={}){
    source.setAttribute('aria-keyshortcuts','Control+Shift+\\ Meta+Shift+\\');
    if(!source.title)source.title='按 Ctrl + Shift + 反斜杠跳到配对括号（Mac 用 ⌘ 代替 Ctrl）';
    let overlay,observer,painted,brackets,active;
    function indicate(){
        const caret=source.selectionStart;
        const next=caret===source.selectionEnd?bracketAtCaret(brackets,caret):null;
        if(next===active)return;
        active?.node.classList.remove('tt-bracket-match','tt-bracket-unmatched');
        active?.partner?.node.classList.remove('tt-bracket-match');
        active=next;
        if(active){
            active.node.classList.add(active.partner?'tt-bracket-match':'tt-bracket-unmatched');
            active.partner?.node.classList.add('tt-bracket-match');
        }
    }
    function scroll(){
        if(overlay){
            overlay.scrollTop=source.scrollTop;
            overlay.scrollLeft=source.scrollLeft;
        }
    }
    function refresh(){
        if(!overlay)return;
        const value=source.value;
        if(value!==painted){
            brackets=paint(overlay,value,tokens?.(value)??[],lineScoped);
            painted=value;active=null;
            layout?.(source,overlay);
        }
        indicate();scroll();
    }
    function focus(){
        if(overlay)return;
        overlay=document.createElement('pre');overlay.className=overlayClass;
        overlay.setAttribute('aria-hidden','true');
        source.before(overlay);refresh();
        for(const [name,fn] of Object.entries(events))source.addEventListener(name,fn);
        if(layout){
            observer=new ResizeObserver(()=>{if(overlay){layout(source,overlay);scroll();}});
            observer.observe(source);
        }
    }
    function blur(){
        for(const [name,fn] of Object.entries(events))source.removeEventListener(name,fn);
        observer?.disconnect();observer=null;
        overlay?.remove();overlay=null;
        painted=undefined;brackets=null;active=null;
    }
    function jump(event){
        if(event.defaultPrevented||event.code!=='Backslash'||!event.shiftKey||!(event.ctrlKey||event.metaKey)||event.altKey||event.isComposing)return;
        refresh();
        const other=active?.partner;
        if(!other)return;
        event.preventDefault();
        source.setSelectionRange(other.offset+1,other.offset+1);
        other.node.scrollIntoView({block:'nearest',inline:'nearest',behavior:'instant'});
        source.scrollTop=overlay.scrollTop;
        source.scrollLeft=overlay.scrollLeft;
        refresh();
    }
    const events={input:refresh,selectionchange:refresh,select:refresh,
        keydown:jump,keyup:refresh,pointerup:refresh,scroll};
    source.addEventListener('focus',focus);
    source.addEventListener('blur',blur);
    if(document.activeElement===source)focus();
    return {refresh,dispose(){
        blur();
        source.removeEventListener('focus',focus);
        source.removeEventListener('blur',blur);
    }};
}
