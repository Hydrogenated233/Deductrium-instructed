// The editor and proof checker keep every row. Only nearby previews need
// syntax spans and hover handlers.
export class TypeRowPreviews {
    rows = new WeakMap();
    nearby = new Set();
    queued = new Set();
    frame = 0;

    constructor(list, render) {
        this.render = render;
        this.retained = new Set();
        this.observer = new IntersectionObserver(entries => {
            for (const {target, isIntersecting} of entries) {
                if (!target.isConnected) {
                    this.forget(target);
                } else if (isIntersecting) {
                    this.nearby.add(target);
                    this.enqueue(target);
                } else {
                    this.nearby.delete(target);
                    this.queued.delete(target);
                    this.clearRich(target);
                }
            }
        }, {root: list.closest('.lane-scroll'), rootMargin: '180px 0px'});
        // Recheck retained previews after a text selection is released.
        this.abort = new AbortController();
        document.addEventListener('selectionchange', () => this.sweep(), {signal:this.abort.signal});
    }

    register(wrapper, input, preview, feedback) {
        this.rows.set(wrapper, {input, preview, feedback});
    }

    plain(wrapper) {
        const row = this.rows.get(wrapper);
        if (!row) return;
        row.preview.textContent = row.input.value;
        row.rich = false;
    }

    pending(input) {
        const wrapper = input.parentElement, row = this.rows.get(wrapper);
        this.observer.unobserve(wrapper);
        this.nearby.delete(wrapper);
        this.queued.delete(wrapper);
        this.retained.delete(wrapper);
        row.ast = null;
        row.feedback.replaceChildren();
        this.plain(wrapper);
        if (!input.matches(':focus')) {
            row.preview.classList.remove('hide');
            input.classList.add('hide');
        }
    }

    checked(wrapper, ast) {
        const row = this.rows.get(wrapper);
        row.ast = ast;
        this.plain(wrapper);
        if (ast) this.observer.observe(wrapper);
        else this.observer.unobserve(wrapper);
        if (this.nearby.has(wrapper)) this.enqueue(wrapper);
    }

    enqueue(wrapper) {
        this.queued.add(wrapper);
        if (!this.frame) this.frame = requestAnimationFrame(() => this.flush());
    }

    flush() {
        this.frame = 0;
        const start = performance.now();
        for (const wrapper of this.queued) {
            this.queued.delete(wrapper);
            const row = this.rows.get(wrapper);
            if (!wrapper.isConnected) this.forget(wrapper);
            else if (row.ast && !row.rich && row.input.classList.contains('hide')) {
                row.preview.replaceChildren(this.render(row.input, row.ast));
                if (row.input.dataset.schematic) row.preview.prepend('可实例化的定义　');
                row.rich = true;
            }
            if (performance.now() - start >= 7) break;
        }
        if (this.queued.size) this.frame = requestAnimationFrame(() => this.flush());
    }

    clearRich(wrapper) {
        const row = this.rows.get(wrapper);
        if (!row?.rich) return;
        const selection = document.getSelection();
        if (selection?.rangeCount && !selection.isCollapsed && selection.getRangeAt(0).intersectsNode(row.preview)) {
            this.retained.add(wrapper);
            return;
        }
        this.retained.delete(wrapper);
        this.plain(wrapper);
    }

    sweep() {
        for (const wrapper of this.retained) {
            if (!this.nearby.has(wrapper)) this.clearRich(wrapper);
        }
    }

    refresh() {
        for (const wrapper of this.nearby) {
            this.clearRich(wrapper);
            this.enqueue(wrapper);
        }
    }

    forget(wrapper) {
        this.observer.unobserve(wrapper);
        this.nearby.delete(wrapper);
        this.queued.delete(wrapper);
        this.retained.delete(wrapper);
    }

    dispose() {
        this.observer.disconnect();
        cancelAnimationFrame(this.frame);
        this.abort.abort();
    }
}
