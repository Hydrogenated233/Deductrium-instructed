// Only abbreviate the propositional fragment. In other exercises the same
// characters can belong to inequalities, set builders or type syntax.
const symbols = {'<>':' ↔ ', '>':' → ', '~':'¬', '&':' ∧ ', '|':' ∨ '};
export function notation(q) {
    if (q.kind !== 'p' && q.kind !== 'd') return '';
    const input = q.target;
    if (input.length > 48 || !/^(?:[a-z0-9$(),~&|>⊢]|<>)+$/.test(input)) return '';
    const display = input.replace(/<>|[>~&|]/g, op => symbols[op]);
    return display === input ? '' : display;
}
