// Both commands put a named rule on the shelf. Only m consumes the current
// propositions. Keep the formula in the identity of an mcpt proof.
export function recordedRule(command){
    return /^(?:m|mcpt \S+) (\S+)$/.exec(command)?.[1];
}
