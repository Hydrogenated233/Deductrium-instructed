import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

// Each edit pins the first reference line (1-based), line counts on
// each side and SHA-256 of JSON.stringify([removedLines, insertedLines]).
// All intervening lines and the tail must match verbatim.
export function auditEdits(baseline,guided,edits){
  const a=baseline.split('\n'),b=guided.split('\n');
  let i=0,j=0;
  for(const [line,removed,inserted,digest] of edits){
    const start=line-1;
    assert(start>=i);
    assert.deepEqual(b.slice(j,j+start-i),a.slice(i,start),'内核出现未审计改动，原版起始行 '+(i+1));
    j+=start-i;
    const change=[a.slice(start,start+removed),b.slice(j,j+inserted)];
    assert.equal(createHash('sha256').update(JSON.stringify(change)).digest('hex'),digest,
      '内核改动与审计记录不符，原版第 '+line+' 行，导学版第 '+(j+1)+' 行');
    i=start+removed;
    j+=inserted;
  }
  assert.deepEqual(b.slice(j),a.slice(i),'内核末段出现未审计改动');
}
