// Exercise the same parser and polynomial engine embedded in the offline page.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const code = readFileSync(new URL('../widget/Circuit.js',import.meta.url),'utf8')
  .split('function drawTree')[0].split("from 'react';")[1];
const {examples,parse,run,compile} = await import('data:text/javascript,' +
  encodeURIComponent(code+'\nexport {examples,parse,run,compile}'));
const rule=parse(examples["Rule 30"]);
assert.equal([7,6,5,4,3,2,1,0].map(i=>run(rule,{l:i>>2,c:i>>1&1,r:i&1})).join(''),'00011110');
assert.throws(()=>parse('x AND ('));
assert.throws(()=>parse('x y'));
for(const source of [...Object.values(examples),'0','1','NOT x','(x OR y) XOR NOT x']){
  const t=parse(source);
  for(const reduced of [true,false]){
    const terms=compile(t,reduced);
    for(let i=0;i<16;i++){
      const x=i&1,y=i>>1&1,z=i>>2&1,s=i>>3;
      const a={x,y,z,s,l:x,c:y,r:z};
      const p=terms.reduce((v,[k,c])=>v+[...k].reduce((a0,key)=>a0*BigInt(a[key]),c),0n);
      assert.equal(p,BigInt(run(t,a)),source);
    }
  }
}
console.log('Rule 30 and polynomial vertex checks passed.');
