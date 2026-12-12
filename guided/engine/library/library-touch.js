export function bindTouchDrag(library) {
    const controller = new AbortController();
    const options = {signal:controller.signal};
    let gesture;
    const clear = () => {
        clearTimeout(gesture?.timer);
        gesture = null;
    };
    const cancel = () => {
        if (gesture?.active) library.endDrag();
        clear();
    };
    library.shelf.addEventListener('touchstart', ev => {
        if (gesture || ev.touches.length !== 1 || library.dragKeys) return;
        const row = ev.target.closest('.rule-row');
        if (!row || ev.target.closest('input, .folder-tree-actions')) return;
        const {identifier, clientX, clientY} = ev.touches[0];
        const key = row.dataset.key;
        gesture = {identifier, clientX, clientY, timer:setTimeout(() => {
            if (!row.isConnected || !library.tree.nodes.has(key) || library.dragKeys) return clear();
            gesture.active = true;
            library.beginDrag(key);
        }, 300)};
    }, {...options, passive:true});
    library.shelf.addEventListener('contextmenu', ev => {
        if (gesture?.active) ev.preventDefault();
    }, options);
    document.addEventListener('touchstart', ev => {
        if (ev.touches.length > 1) cancel();
    }, {...options, passive:true});
    document.addEventListener('touchmove', ev => {
        if (!gesture) return;
        const touch = [...ev.touches].find(touch => touch.identifier === gesture.identifier);
        if (!touch) return cancel();
        const {clientX, clientY} = touch;
        if (!gesture.active) {
            if (Math.hypot(clientX-gesture.clientX, clientY-gesture.clientY) > 5) clear();
            return;
        }
        if (!ev.cancelable) return cancel();
        ev.preventDefault();
        gesture.moved = true;
        library.updateDrag(document.elementFromPoint(clientX,clientY),clientY);
    }, {...options, passive:false});
    document.addEventListener('touchend', ev => {
        if (!gesture) return;
        const touch = [...ev.changedTouches].find(touch => touch.identifier === gesture.identifier);
        if (!touch) return;
        if (gesture.active) {
            ev.preventDefault();
            if (gesture.moved) library.finishDrag(document.elementFromPoint(touch.clientX,touch.clientY), touch.clientY);
            else library.endDrag();
        }
        clear();
    }, {...options, passive:false});
    document.addEventListener('touchcancel', cancel, options);
    return () => { cancel(); controller.abort(); };
}
