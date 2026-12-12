import * as foundations from './groups/groups-foundations.mjs';
import * as pureMath from './groups/groups-math.mjs';
import * as typeBasics from './groups/groups-type.mjs';
import * as homotopy from './groups/groups-hott.mjs';
import * as cardinality from './groups/groups-cardinal.mjs';

import * as numbers from './logic/number-systems.mjs';
const chapters=[foundations,pureMath,numbers,typeBasics,homotopy,cardinality];
export const groupSpecs=Object.assign({},...chapters.map(c=>c.groups));
export const purposes=Object.assign({},...chapters.map(c=>c.purposes));
