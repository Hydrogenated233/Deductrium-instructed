import {recordedRule} from '../classic-commands.mjs';
import keys from './hint-index.mjs';
import {numberNotes} from '../number-notes.mjs';
import {sheetPassages} from './index.mjs';

// The textbook starts from empty notes. Its fourth table may be the
// continuous guide's second, or a lemma proved in another question.
export function hintSheets(line,sheets){
    const notes=line>=2785?numberNotes(sheets):null;
    return sheets.map((sheet,i)=>{
        const rule=recordedRule(sheet.commands.at(-1));
        return {...sheet,rule,rowNotes:notes?.[i],groups:sheetPassages(keys[rule||line],sheet)};
    });
}
