import { AssertionSystem } from "./assertion.js";
import { ASTParser } from "./astparser.js";
import { initFormalSystem } from "./initial.js";
import { RuleParser } from "./metarule.js";
const astparser = new ASTParser;
export class SavesParser {
    creative = false;
    constructor(creative) {
        this.creative = creative;
        this.bug260616fixer.fixbug260616 = true;
    }
    serializeDeductionStep(s) {
        return [
            s.deductionIdx, s.conditionIdxs,
            s.replaceValues.map(v => astparser.stringifyTight(v))
        ];
    }
    serializeProposition(p) {
        const value = astparser.stringifyTight(p.value);
        const step = p.from ? this.serializeDeductionStep(p.from) : null;
        return [value, step];
    }
    deserializeDeductionStep(v) {
        return { conditionIdxs: v[1], deductionIdx: v[0], replaceValues: v[2].map(v => astparser.parse(v)) };
    }
    deserializeProposition(v) {
        return {
            value: astparser.parse(v[0]),
            from: v[1] ? this.deserializeDeductionStep(v[1]) : null
        };
    }
    serializeDeduction(deduction) {
        const value = astparser.stringifyTight(deduction.value);
        const steps = deduction.steps?.map(s => this.serializeDeductionStep(s));
        // if fs has tempvars record, then serialize it
        return deduction.tempvars?.size ? [value, deduction.from, steps, Array.from(deduction.tempvars)] : [value, deduction.from, steps];
    }
    // 26-3-30: bug fix: rule "<.a1_n" not exist, use ":c{rec},.cs" instead
    fixbug260330_(num) {
        return num === 3 ? ":ca1,.cs" : (":c" + this.fixbug260330_(num - 1) + ",.cs");
    }
    fixbug260330(s) {
        const num = Number(s.match(/>\.a1\_([1-9][0-9]*)$/)[1]);
        return s.replace(/>\.a1\_([1-9][0-9]*)$/, this.fixbug260330_(num));
    }
    // rule :.=t is invalid but can be generated   ==convert it to==>   :.=t,.=t
    // use a wrong version parser to generate 
    bug260616fixer = new RuleParser;
    ruleparser = new RuleParser;
    fixbug260616(s) {
        if (s.split(":").length > s.split(",").length || s.split(":").length < s.split(",").length) {
            try {
                this.ruleparser.parse(s);
            }
            catch (e) {
                return this.bug260616fixer.stringify(this.bug260616fixer.parse(s));
            }
            return s;
        }
        return s;
    }
    assert = new AssertionSystem;
    deserializeDeduction(name, fs, sd) {
        // deserialized data is reliable, no need to regen tempvars
        // fix bugs for nested #nf funcs 26-7-5
        const val = astparser.parse(sd[0]);
        try {
            this.assert.expand(val, false);
        }
        catch (e) { }
        fs.addDeduction(name, val, sd[1], sd[2]?.map(e => ({
            deductionIdx: e[0].includes(">.a1_") ? this.fixbug260330(e[0]) : e[0].includes(":") ? this.fixbug260616(e[0]) : e[0], conditionIdxs: e[1], replaceValues: e[2].map(v => astparser.parse(v))
        })), sd[3] ? new Set(sd[3]) : new Set());
    }
    serialize(gui) {
        const fs = gui.formalSystem;
        const dlist = gui.deductions;
        const userD = {};
        for (const [n, d] of Object.entries(fs.deductions)) {
            // save a..x
            if (!d.from.endsWith("*") && !n.endsWith("x"))
                continue;
            if (n.startsWith("c") || n.startsWith("<") || n.startsWith(">") || n.startsWith("v") || n.startsWith("u") || n.startsWith("e") || n.startsWith(".")) {
                continue;
            }
            userD[n] = this.serializeDeduction(d);
        }
        // addMetaMacro prefixes the formal parameters with $$ in both the
        // signature and the rule tree. Save the tree in the rule parser's
        // notation, never a second executable copy of the generated rule.
        const meta = [];
        for (const name of gui.metarules) {
            const m = fs.metaMacro[name];
            if (m) meta.push([name, m.inputs.map(v => v.slice(2)), this.ruleparser.stringify(m.output)]);
        }
        const props = gui.getProps();
        return JSON.stringify([
            Array.from(fs.consts), Array.from(fs.fns), Array.from(fs.verbs), [meta, ...gui.metarules], userD, dlist, props.map(s => this.serializeProposition(s))
        ]);
    }
    deserializeArr(fs, arr) {
        // 
        if (arr.length < 7)
            arr.splice(2, 0, [], []);
        const [arrC, arrFn, arrVb, arrM, dictD, arrD, arrP] = arr;
        for (const v of arrC) {
            fs.consts.add(v);
        }
        for (const v of arrFn) {
            fs.fns.add(v);
        }
        for (const v of arrVb) {
            fs.verbs.add(v);
        }
        for (const [k, v] of Object.entries(dictD)) {
            if (v.length)
                this.deserializeDeduction(k, fs, v);
        }
        if (arrP)
            for (const v of arrP) {
                fs.propositions.push(this.deserializeProposition(v));
            }
        return { fs, arrD, arrM };
    }
    deserializeMetaMacro(gui, arr) {
        const fs = gui.formalSystem;
        if (!Array.isArray(arr)) throw Error("元宏记录损坏。");
        for (const entry of arr) {
            if (!Array.isArray(entry) || entry.length !== 3) throw Error("元宏记录损坏。");
            const [name, inputs, rule] = entry;
            if (typeof name !== "string" || !/^[a-zA-Z0-9_]+$/.test(name) ||
                !gui.metarules.includes(name) || !Array.isArray(inputs) ||
                !inputs.every(v => typeof v === "string" && v) || typeof rule !== "string" || !rule)
                throw Error("元宏记录损坏。");
            fs.addMetaMacro(name, inputs, this.ruleparser.parse(rule), "元宏录制*");
        }
        for (const name of gui.metarules) {
            if (!Object.hasOwn(fs.metaRules, name)) throw Error("缺少元规则定义：" + name);
        }
    }
    // Inactive experiments need the same parser checks before an import
    // commits, without mounting another editor or rendering its rule shelf.
    readSystem(str) {
        const {fs} = initFormalSystem(this.creative);
        const data = this.deserializeArr(fs, JSON.parse(str));
        if (data.arrM.length) {
            const metarules = Array.from(new Set(data.arrM.slice(1)));
            this.deserializeMetaMacro({formalSystem:fs, metarules}, data.arrM[0]);
            data.metarules = metarules;
        }
        return data;
    }
    deserialize(gui, str) {
        const fsdata = this.readSystem(str);
        const skipRendering = gui.skipRendering;
        gui.skipRendering = true;
        const savedMetarules = gui.formalSystem.fastmetarules;
        gui.formalSystem = fsdata.fs;
        gui.formalSystem.fastmetarules = savedMetarules;
        gui.deductions = fsdata.arrD;
        // 25-11-25: bug fix player's progress
        if (gui.deductions.includes("apn3") && !gui.deductions.includes("apn4") && !gui.deductions.includes("apn5")) {
            gui.deductions.push("apn4", "apn5");
        }
        if (fsdata.metarules) gui.metarules = fsdata.metarules;
        gui.skipRendering = skipRendering;
        gui.updatePropositionList(true);
        gui.updateDeductionList();
        gui.updateMetaRuleList(true);
    }
}
