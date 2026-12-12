import {readings as formalReadings} from '../content/logic/fs-readings.mjs';
import {readings as typeReadings} from '../content/types/type-readings.mjs';
import {sections as typeSections} from '../content/types/tt-sections.mjs';

const workedExamples=typeSections.flatMap(section=>section.blocks.filter(block=>block.exercise).map(block=>({
  section:section.id, exercise:block.exercise, title:block.title, paragraphs:[block.text], example:block.example
})));
export const courseReadings = [...formalReadings,...typeReadings,...workedExamples];

export function readingDetails(reading) {
  const details=document.createElement('details');
  details.className='toolbox reading';
  const heading=document.createElement('summary');
  heading.textContent='推导讲义 · '+reading.title;
  details.append(heading);
  for(const text of reading.paragraphs){
    const p=document.createElement('p');p.textContent=text;details.append(p);
  }
  if(reading.example){
    const pre=document.createElement('pre');pre.className='example';pre.textContent=reading.example;details.append(pre);
  }
  if(reading.source){
    const a=document.createElement('a');a.textContent=reading.source.title;a.href=reading.source.url;
    a.target='_blank';a.rel='noopener noreferrer';details.append(a);
  }
  return details;
}
