// The original save stores each folder as a header followed by its entire subtree.
// A colon is forbidden in rule names; "root" itself is a valid user macro.
export const ROOT = ':root';
export const isFolder = value => value.startsWith('< f >');

export class RuleTree {
    constructor(records) {
        this.root = {key:ROOT, title:'规则库', children:[], parent:null};
        this.nodes = new Map([[ROOT, this.root]]);
        const stack = [{folder:this.root, end:records.length}];
        records.forEach((value, index) => {
            while (stack.length > 1 && index >= stack.at(-1).end) stack.pop();
            const {folder:parent, end} = stack.at(-1);
            let node;
            if (isFolder(value)) {
                const [title, count, uuid, state] = value.slice(5).split('::');
                node = {key:'folder:'+uuid, uuid, title, state, children:[], count:Number(count), parent};
                stack.push({folder:node, end:Math.min(end, index + 1 + node.count)});
            } else {
                node = {key:value, title:value, parent};
            }
            parent.children.push(node);
            this.nodes.set(node.key, node);
        });
    }

    path(node) {
        const path = [];
        while (node) { path.unshift(node); node = node.parent; }
        return path;
    }

    addFolder(parent, title) {
        this.checkName(parent, title);
        const uuid = crypto.randomUUID?.() ?? Array.from(crypto.getRandomValues(new Uint32Array(4)),
            value => value.toString(16).padStart(8,'0')).join('');
        const folder = {key:'folder:'+uuid, uuid, title, state:'-', children:[], count:0, parent};
        parent.children.push(folder);
        this.nodes.set(folder.key, folder);
        return folder;
    }

    checkName(parent, title, except) {
        if (!title || title.includes('::') || title.includes('-(=)-')) throw Error('文件夹名不能为空，也不能包含存档分隔符。');
        if (parent.children.some(node => node !== except && node.title === title)) throw Error('这个目录里已有同名项目，请换一个名字。');
    }

    move(keys, parent, before) {
        if (!parent?.children || (before && before.parent !== parent)) throw Error('目标目录已更改，请重新选择。');
        const selected = new Set(keys);
        if ([...selected].some(key => !this.nodes.has(key))) throw Error('部分项目已更改，请重新选择。');
        if (this.path(parent).some(node => selected.has(node.key))) throw Error('文件夹不能移入自身或它的子目录。');
        // Map iteration follows the original preorder, including selections made backwards.
        const items = [...this.nodes.values()].filter(node => selected.has(node.key)
            && !this.path(node.parent).some(ancestor => selected.has(ancestor.key)));
        if (!items.length || items.includes(before)) return false;
        const siblings = new Set(parent.children.filter(node=>!items.includes(node)).map(node=>node.title));
        for (const item of items) {
            if (siblings.has(item.title)) throw Error('目标目录里有同名项目，所选项目仍在原处。');
            siblings.add(item.title);
        }
        for (const item of items) item.parent.children.splice(item.parent.children.indexOf(item), 1);
        parent.children.splice(before ? parent.children.indexOf(before) : parent.children.length, 0, ...items);
        for (const item of items) item.parent = parent;
        return true;
    }

    remove(node) {
        const siblings = node.parent.children;
        const children = node.children ?? [];
        siblings.splice(siblings.indexOf(node), 1, ...children);
        for (const child of children) child.parent = node.parent;
        this.nodes.delete(node.key);
    }

    serialize() {
        const records = [];
        const visit = node => {
            const index = records.push(node.title) - 1;
            if (!node.children) return;
            node.children.forEach(visit);
            node.count = records.length - index - 1;
            records[index] = '< f >'+node.title+'::'+node.count+'::'+node.uuid+'::'+node.state;
        };
        this.root.children.forEach(visit);
        return records;
    }
}
