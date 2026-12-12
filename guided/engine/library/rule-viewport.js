// Keep one native scrollbar for the reference lane. Wrapped formulas are measured
// at their actual height; a long expression never needs its own scroll container.
export class RuleViewport {
    constructor(list, makeRow) {
        this.list = list;
        this.scroller = list.closest('.lane-scroll');
        this.makeRow = makeRow;
        this.rows = new Map();
        this.heights = new Map();
        this.items = [];
        this.offsets = [0];
        this.measureWidth = 0;
        this.frame = 0;
        this.refresh = () => {
            if (!this.frame) this.frame = requestAnimationFrame(() => { this.frame = 0; this.paint(); });
        };
        this.scroller.addEventListener('scroll', this.refresh, {passive:true});
        this.observer = new ResizeObserver(entries => {
            let changed = false;
            for (const entry of entries) {
                if (entry.target === this.scroller) {
                    if (!entry.contentRect.width) continue;
                    if (this.measureWidth !== entry.contentRect.width) {
                        this.measureWidth = entry.contentRect.width;
                        this.heights.clear(); changed = true;
                    }
                    this.refresh();
                } else {
                    const key = entry.target.dataset.key;
                    if (this.rows.get(key) !== entry.target) continue;
                    const height = entry.borderBoxSize?.[0]?.blockSize || entry.target.offsetHeight;
                    if (height && height !== this.heights.get(key)) {
                        this.heights.set(key, height); changed = true;
                    }
                }
            }
            if (changed) { this.reflow(true); this.refresh(); }
        });
        this.observer.observe(this.scroller);
    }

    scrollAnchor() {
        const top = this.scroller.getBoundingClientRect().top;
        for (const row of this.list.children) {
            if (!row.dataset.key) continue;
            const box = row.getBoundingClientRect();
            if (box.bottom > top && box.top < top + this.scroller.clientHeight)
                return {key:row.dataset.key, offset:top - box.top};
        }
        const relative = top - this.list.getBoundingClientRect().top;
        const index = this.indexAt(relative);
        const item = this.items[index];
        return item
            ? {key:item.key, offset:relative - this.offsets[index]}
            : null;
    }

    reset(items, anchor) {
        for (const row of this.rows.values()) this.observer.unobserve(row);
        this.rows.clear();
        this.list.replaceChildren();
        this.items = items;
        this.reflow();
        if (anchor) {
            const index = items.findIndex(item => item.key === anchor.key);
            if (index >= 0) {
                const relative = this.scroller.getBoundingClientRect().top - this.list.getBoundingClientRect().top;
                const height = this.offsets[index+1] - this.offsets[index];
                this.scroller.scrollTop += this.offsets[index] + Math.min(anchor.offset, height-1) - relative;
            }
        }
        this.paint();
    }

    reflow(preserveScroll=false) {
        const relative = this.scroller.getBoundingClientRect().top - this.list.getBoundingClientRect().top;
        const anchor = preserveScroll && relative > 0 ? this.indexAt(relative) : -1;
        const previous = this.offsets[anchor];
        const atEnd = this.scroller.scrollTop > 0 && this.scroller.scrollTop + this.scroller.clientHeight >= this.scroller.scrollHeight - 2;
        this.offsets = [0];
        for (const item of this.items) this.offsets.push(this.offsets.at(-1) + (this.heights.get(item.key) || 36));
        this.list.style.height = this.offsets.at(-1)+'px';
        for (const row of this.rows.values()) row.style.transform = 'translateY('+this.offsets[row.dataset.index]+'px)';
        if (preserveScroll && atEnd) this.scroller.scrollTop = this.scroller.scrollHeight;
        else if (anchor >= 0) this.scroller.scrollTop += this.offsets[anchor] - previous;
    }

    indexAt(position) {
        let lo = 0, hi = this.items.length;
        while (lo < hi) {
            const mid = (lo+hi) >>> 1;
            if (this.offsets[mid+1] <= position) lo = mid+1;
            else hi = mid;
        }
        return lo;
    }

    paint() {
        const relative = this.scroller.getBoundingClientRect().top - this.list.getBoundingClientRect().top;
        const first = Math.max(0, this.indexAt(relative)-4);
        const end = Math.min(this.items.length, this.indexAt(relative + this.scroller.clientHeight)+5);
        const visible = new Set(this.items.slice(first, end).map(node => node.key));
        for (const [key, row] of this.rows) {
            // Removing the source element mid-drag cancels native drags in browsers.
            if (visible.has(key) || key === this.dragKey) continue;
            this.observer.unobserve(row); row.remove(); this.rows.delete(key);
        }
        let next = null;
        for (let i=end-1; i>=first; i--) {
            const node = this.items[i];
            let row = this.rows.get(node.key);
            if (!row) {
                row = this.makeRow(node, i);
                this.rows.set(node.key, row);
                this.list.insertBefore(row, next);
                this.observer.observe(row);
            }
            row.style.transform = 'translateY('+this.offsets[i]+'px)';
            next = row;
        }
        const active = this.list.querySelector('.is-focused');
        if (active) this.list.setAttribute('aria-activedescendant',active.id);
        else this.list.removeAttribute('aria-activedescendant');
    }

    reveal(index) {
        if (index < 0 || index >= this.items.length) return;
        const listTop = this.list.getBoundingClientRect().top;
        const lane = this.scroller.getBoundingClientRect();
        const toolbar = this.scroller.querySelector('.rule-navigation');
        const top = lane.top + (toolbar?.offsetHeight || 0);
        const y = listTop + this.offsets[index];
        const bottom = listTop + this.offsets[index+1];
        if (y < top) this.scroller.scrollTop += y - top;
        else if (bottom > lane.bottom) this.scroller.scrollTop += bottom - lane.bottom;
        this.paint();
    }

    dispose() {
        this.scroller.removeEventListener('scroll', this.refresh);
        this.observer.disconnect();
        cancelAnimationFrame(this.frame);
    }
}
