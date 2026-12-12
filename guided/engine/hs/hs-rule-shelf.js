import {Library} from '../library/library.js';
import {ROOT, RuleTree, isFolder} from '../library/rule-tree.mjs';
import {SavesParser} from '../fs/savesparser.js';
import {SyntaxViewer} from '../v2/astrender.js';
import {HSParser} from '../v2/hs/core/parser.js';

const read = value => typeof value === 'function' ? value() : value;

function nativeRecords(hs) {
    const items = [], byName = new Map();
    function visit(nodes) {
        for (const node of nodes) {
            if (!node.uuid) node.uuid = hs.ruleListView.idCounter++;
            if (node.children) {
                const start = items.push('') - 1;
                visit(node.children);
                items[start] = '< f >'+node.name+'::'+(items.length-start-1)+'::hs-'+node.uuid+'::+';
            } else {
                byName.set(node.name, node);
                items.push(node.name);
            }
        }
    }
    visit(hs.ruleList);
    return {items, byName};
}

// Keep the player's folder layout when rewards or a recorded proof add rules.
// Existing items can come from either save format and should appear only once.
function mergedOrder(order, sources) {
    const tree = new RuleTree(order);
    const available = new Set(sources.flat().filter(name => !isFolder(name)));
    function trim(parent) {
        parent.children = parent.children.filter(node => node.children || available.has(node.key));
        parent.children.filter(node => node.children).forEach(trim);
    }
    trim(tree.root);
    function append(parent, source) {
        for (const node of source.children) {
            const found = tree.nodes.get(node.key);
            if (found) {
                if (found.children && node.children) append(found, node);
                continue;
            }
            // Most built-in rules already have a home in an imported library.
            // Skip native category folders that would be entirely redundant.
            if (node.uuid?.startsWith('hs-') && node.children.length && !needsItem(node)) continue;
            const added = {...node, parent};
            parent.children.push(added);
            tree.nodes.set(added.key, added);
            if (node.children) {
                added.children = [];
                append(added, node);
            }
        }
    }
    function needsItem(node) {
        return node.children.some(child => child.children ? needsItem(child) : !tree.nodes.has(child.key));
    }
    for (const source of sources) append(tree.root, new RuleTree(source).root);
    return tree.serialize();
}

function legacyOrder(order, eligible) {
    const result = [];
    function visit(node) {
        if (!node.children) {
            if (eligible.has(node.key)) result.push(node.key);
            return;
        }
        const index = result.push('') - 1;
        node.children.forEach(visit);
        const count = result.length-index-1;
        if (count || !node.uuid.startsWith('hs-')) {
            result[index] = '< f >'+node.title+'::'+count+'::'+node.uuid+'::'+node.state;
        } else result.pop();
    }
    new RuleTree(order).root.children.forEach(visit);
    return result;
}

class RuleShelf extends Library {
    renderNavigation() {
        super.renderNavigation();
        const button = document.getElementById('collect-here');
        button.disabled = this.searching || this.current.key === ROOT && this.collection === ROOT;
        button.textContent = this.collection !== ROOT && this.collection === this.current.key ? '取消在此收录' :
            this.current.key === ROOT ? '改在顶层收录' : '在此收录新规则';
        button.setAttribute('aria-pressed', this.collection === this.current.key);
        button.onclick = () => {
            this.collection = this.collection === this.current.key ? ROOT : this.current.key;
            this.render();
            this.notify();
        };
    }

    lookup(name) {
        const old = this.classic()?.formalSystem.deductions[name];
        const modern = this.hs.hilbertSystem.rules.get(name);
        if (old && this.legacyNames.has(name) && (!modern || old.steps?.length && old.from?.endsWith('*'))) {
            const known = this.lookupClassic?.(name);
            if (known) return known;
            let record = this.cached.get(old);
            if (!record) {
                const gui = this.classic(), formula = gui.cmd.astparser.stringifyTight(old.value);
                record = this.record(formula, old.from);
                this.cached.set(old, record);
            }
            return record;
        }
        if (!modern) return this.lookupClassic?.(name) || this.index.get(name);
        let record = this.cached.get(modern);
        if (!record) {
            const formula = modern.toString(), source = modern.step ? '录制规则' : '推理规则';
            record = {formula, display:formula, source, keywords:(source+' '+formula).toLowerCase()};
            this.cached.set(modern, record);
        }
        return record;
    }

    use(name) {
        try {
            const old = this.classic()?.formalSystem.deductions[name];
            if (!this.native.has(name) || (this.legacyNames.has(name) && old?.steps?.length && old.from?.endsWith('*'))) {
                name = this.applyLegacy?.(name) || name;
            }
            this.message('');
            if (this.hs.cmdEngine.isExecuting() || this.hs.navigator.active)
                this.hs.ruleListView.onRowClick({name});
            else this.hs.cmdEngine.run(name);
            if (document.getElementById('cmd-error').style.display === 'none') this.onRuleUsed?.();
        } catch (error) {
            this.message(error.message || String(error));
        }
    }

    row(node, index) {
        const row = super.row(node,index);
        if (node.children || this.editing) return row;
        const native = this.native.get(node.key);
        const legacy = this.classic()?.formalSystem.deductions[node.key];
        if (native && this.hs.hilbertSystem.rules.get(node.key) && !(legacy?.steps?.length && legacy.from?.endsWith('*'))) {
            const formula = row.querySelector('.rule-formula');
            const span = document.createElement('span');
            formula.replaceChildren(span);
            new SyntaxViewer(span,new HSParser(),this.lookup(node.key).formula,'rule');
        }
        const items = native ? this.hs.ruleListView.menuItems(native).filter(item => item.action !== 'rename') : [];
        if (legacy?.steps?.length)
            items.push({action:'savedSteps',label:'查看存档推导'});
        if (!items.length) return row;
        const button = document.createElement('button');
        button.className = 'rule-actions';
        button.type = 'button';
        button.textContent = '⋯';
        button.setAttribute('aria-label', node.title+'的操作');
        button.onclick = () => this.openMenu(native || {name:node.key},items,button);
        row.oncontextmenu = event => { event.preventDefault(); button.click(); };
        row.append(button);
        return row;
    }

    openMenu(node, items, button) {
        this.menu?.remove();
        const menu = document.createElement('div');
        this.menu = menu;
        menu.className = 'rule-action-menu';
        menu.setAttribute('aria-label', node.name+'的操作');
        menu.popover = 'auto';
        for (const item of items) {
            const action = document.createElement('button');
            action.type = 'button';
            action.textContent = item.label;
            action.onclick = async () => {
                menu.hidePopover();
                if (item.action === 'savedSteps') {
                    const {showSavedSteps} = await import('./hs-saved-steps.js');
                    const panel = document.getElementById('saved-rule-steps');
                    showSavedSteps(this.classic(),node.name,panel);
                    panel.scrollIntoView({block:'nearest'});
                    return;
                }
                this.hs.ruleListView.onMenuAction(node,item.action);
            };
            menu.append(action);
        }
        document.body.append(menu);
        menu.addEventListener('toggle', event => {
            if (event.newState === 'closed') menu.remove();
        });
        menu.showPopover();
        const bounds = button.getBoundingClientRect();
        menu.style.left = Math.max(0, Math.min(bounds.left, innerWidth-menu.offsetWidth))+'px';
        menu.style.top = Math.max(0, Math.min(bounds.bottom, innerHeight-menu.offsetHeight))+'px';
        menu.firstElementChild.focus();
    }
}

export function attachRuleShelf(hs, {classic, classicFavorites, lookupClassic, applyLegacy, onchange, onRuleUsed, saved, creative = false} = {}) {
    const oldGui = () => read(classic);
    const order = Array.isArray(saved?.order) ? [...saved.order] : [];
    const gui = {
        deductions:order,
        deductionList:document.getElementById('deduct-list'),
        prettyPrint:value => oldGui()?.prettyPrint(value) ?? value,
        cmd:{
            astparser:{parse:() => null},
            onClickSubAst:name => shelf.use(name),
            testBadNewName:name => shelf.tree.nodes.has(name) ? '规则库里已有这个名称。' : null
        },
        updatePropositionList() {},
        formalSystem:{
            deductions:{},
            renameDeduction(name, title) {
                const classicGui = oldGui(), native = shelf.native.get(name);
                if (shelf.legacyNames.has(name)) {
                    const bad = classicGui.cmd.testBadNewName(title);
                    if (bad) throw Error(bad);
                    if (native && (!classicGui.formalSystem.deductions[name] || /^[mad.]/.test(name)))
                        throw Error('系统规则保留了固定名称。');
                    if (native && !hs.ruleListView.onRename(native,title)) throw Error('这条规则当前无法重命名。');
                    try {
                        classicGui.formalSystem.renameDeduction(name,title);
                    } catch (error) {
                        if (native) {
                            native.name = title;
                            hs.ruleListView.onRename(native,name);
                            native.name = name;
                        }
                        throw error;
                    }
                    classicGui.deductions[classicGui.deductions.indexOf(name)] = title;
                    shelf.legacyNames.delete(name);
                    shelf.legacyNames.add(title);
                } else if (!native || !hs.ruleListView.onRename(native,title)) {
                    throw Error('这条规则当前无法重命名。');
                }
                if (native) {
                    native.name = title;
                    shelf.native.delete(name);
                    shelf.native.set(title,native);
                }
            }
        }
    };
    function persist() {
        const classicGui = oldGui();
        if (classicGui) {
            const exported = legacyOrder(order,shelf.legacyNames);
            classicGui.deductions.splice(0,classicGui.deductions.length,...exported);
        }
        const favorites = read(classicFavorites);
        if (typeof favorites?.clear === 'function') {
            favorites.clear();
            shelf.favorites.forEach(name => favorites.add(name));
        }
        onchange?.();
    }
    const shelf = new RuleShelf(gui,saved?.favorites ?? read(classicFavorites) ?? [],persist);
    Object.assign(shelf,{hs, classic:oldGui, lookupClassic, applyLegacy, onRuleUsed,
        collection:saved?.collection || (hs.activeRuleFolder && 'folder:hs-'+hs.activeRuleFolder.uuid) || ROOT});
    function refresh() {
        const legacy = oldGui()?.deductions || [], modern = nativeRecords(hs);
        const previous = shelf.native;
        shelf.native = modern.byName;
        shelf.legacyNames = new Set(legacy.filter(name => !isFolder(name)));
        let merged = mergedOrder(order,[legacy,modern.items]);
        if (previous && shelf.collection !== ROOT) {
            const incoming = [...modern.byName.keys()].filter(name => !previous.has(name)
                && !shelf.legacyNames.has(name) && hs.hilbertSystem.rules.get(name)?.step);
            if (incoming.length) {
                const tree = new RuleTree(merged), folder = tree.nodes.get(shelf.collection);
                if (folder?.children) {
                    const distinct = incoming.filter(name => !folder.children.some(node => node.title === name));
                    if (distinct.length) tree.move(distinct,folder);
                    merged = tree.serialize();
                }
            }
        }
        order.splice(0,order.length,...merged);
        shelf.render();
    }
    // The kernel owns a rule tree for schema replay and macro commands. Paint
    // its changes through the same virtual viewport used for the saved library.
    const view = hs.ruleListView;
    view.rowsContainer.replaceChildren();
    view.renderList = () => { refresh(); view.onAfterRender?.(); };
    refresh();
    const classicGui = oldGui();
    if (classicGui?.deductions.length >= 100) {
        gui.formalSystem.fastmetarules = classicGui.formalSystem.fastmetarules;
        shelf.buildIndex(new SavesParser(creative).serialize(classicGui),creative);
    } else if (classicGui) {
        for (const name of shelf.legacyNames) {
            if (shelf.native.has(name) || classicGui.formalSystem.deductions[name]) continue;
            try {
                const rule = classicGui.getDeduction(name);
                if (rule) shelf.index.set(name,shelf.record(classicGui.cmd.astparser.stringifyTight(rule.value),rule.from));
            } catch { /* A missing dependency can still be reported when the rule is selected. */ }
        }
        shelf.render();
    }
    return {
        refresh,
        legacyOrder:names => legacyOrder(order,new Set(names)),
        save:() => ({order:[...order], favorites:[...shelf.favorites], collection:shelf.collection})
    };
}
