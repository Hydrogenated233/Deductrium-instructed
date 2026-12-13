export class ASTMgr {
    clone(ast) {
        const newast = {
            type: ast.type, name: ast.name
        };
        if (ast.nodes) {
            newast.nodes = ast.nodes.length === 2 && ast.nodes[0] && ast.nodes[1]
                ? [this.clone(ast.nodes[0]), this.clone(ast.nodes[1])]
                : ast.nodes.map(p => this.clone(p));
        }
        return newast;
    }
    assign(ast, value) {
        const v = this.clone(value);
        ast.type = v.type;
        ast.name = v.name;
        ast.nodes = v.nodes;
    }
    equal(ast1, ast2) {
        if (ast1 === ast2)
            return true;
        if (ast1.name !== ast2.name)
            return false;
        if (ast1.type !== ast2.type)
            return false;
        if (ast1.nodes?.length !== ast2.nodes?.length)
            return false;
        if (ast1.nodes?.length) {
            for (let i = 0; i < ast1.nodes.length; i++) {
                if (!this.equal(ast1.nodes[i], ast2.nodes[i]))
                    return false;
            }
        }
        return true;
    }
    // get all replvars, replNames is a given set to be added in
    getVarNames(ast, varNames, reg) {
        if (ast.type === "replvar" && (reg ? ast.name.match(reg) : true))
            varNames.add(ast.name);
        if (ast.nodes)
            for (const n of ast.nodes) {
                this.getVarNames(n, varNames, reg);
            }
        return varNames;
    }
    // replaceVarNamesInAst(ast: AST, filterReg: RegExp, replaceSrc: RegExp, replaceDst: string) {
    //     if (ast.type === "replvar" && ast.name.match(filterReg)) {
    //         ast.name = ast.name.replace(replaceSrc, replaceDst);
    //     }
    //     if (ast.nodes?.length) {
    //         for (const n of ast.nodes) {
    //             this.replaceVarNamesInAst(n, filterReg, replaceSrc, replaceDst);
    //         }
    //     }
    // }
    // exact replace, without matching $.*s
    // nth: null or -1 for replaceAll, others for replace nth(start from 0) 
    replace(ast, searchValue, replaceValue, preventCircularReplace, nth, matchedTimes = 0) {
        nth ??= -1;
        if (this.equal(ast, searchValue)) {
            if (nth === -1 || (nth === matchedTimes)) {
                this.assign(ast, replaceValue);
                if (preventCircularReplace) {
                    ast.type = "$" + ast.type;
                }
            }
            return matchedTimes + 1;
        }
        if (ast.nodes?.length && !ast.type.startsWith("$")) {
            for (const n of ast.nodes) {
                matchedTimes = this.replace(n, searchValue, replaceValue, preventCircularReplace, nth, matchedTimes);
            }
        }
        return matchedTimes;
    }
    finishReplace(ast) {
        if (ast.type.startsWith("$"))
            ast.type = ast.type.slice(1);
        if (ast.nodes?.length) {
            for (const n of ast.nodes)
                this.finishReplace(n);
        }
    }
    // Build a fresh instance directly. Insertions are independent copies:
    // expand() may later change one occurrence without changing the others.
    instantiate(ast, table) {
        if (ast.type === "replvar" && !ast.nodes && Object.prototype.propertyIsEnumerable.call(table, ast.name)) {
            const copy = this.clone(table[ast.name]);
            // Keep the same own properties as assign(), even for leaves.
            copy.nodes ??= undefined;
            return copy;
        }
        if (ast.type.startsWith("$")) {
            const copy = this.clone(ast);
            this.finishReplace(copy);
            return copy;
        }
        const copy = { type: ast.type, name: ast.name };
        if (ast.nodes)
            copy.nodes = ast.nodes.map(node => this.instantiate(node, table));
        return copy;
    }
    replaceByMatchTable(ast, matchResult, seen = new WeakSet()) {
        // A shared node may already contain the result of this substitution.
        if (seen.has(ast))
            return;
        seen.add(ast);
        if (ast.type === "replvar" && !ast.nodes && Object.prototype.propertyIsEnumerable.call(matchResult, ast.name)) {
            this.assign(ast, matchResult[ast.name]);
        } else if (ast.type.startsWith("$")) {
            this.finishReplace(ast);
        } else if (ast.nodes) {
            for (const child of ast.nodes)
                this.replaceByMatchTable(child, matchResult, seen);
        }
    }
}
