import keys from './hint-index.mjs';
import {sheetPassages} from './index.mjs';

// The textbook starts from empty notes. Its fourth table may be the
// continuous guide's second, or a lemma proved in another question.
export function hintSheets(line,sheets){
    return sheets.map(sheet=>{
        const rule=sheet.commands.at(-1).match(/^m (\S+)$/)?.[1];
        return {...sheet,rule,groups:sheetPassages(keys[rule||line],sheet)};
    });
}
