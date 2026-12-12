import {foundationQuestions} from './questions-foundations.mjs';
import {mathQuestions} from './questions-math.mjs';
import {typeQuestions} from './questions-types.mjs';
import {homotopyQuestions} from './questions-hott.mjs';
import {cardinalQuestions} from './questions-cardinal.mjs';
import {numberQuestions} from '../logic/number-systems.mjs';

// Public questions can be shown and searched before any hint has been bought.
export const reflectionQuestions = {
  ...numberQuestions,
  ...foundationQuestions, ...mathQuestions, ...typeQuestions, ...homotopyQuestions, ...cardinalQuestions
};
