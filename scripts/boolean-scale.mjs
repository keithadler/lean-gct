// Time the same four-corner Boolean evaluator used by the browser.
import {readFileSync} from 'node:fs';
const js=readFileSync(new URL('../widget/Circuit.js',import.meta.url),'utf8');
const packed=js.slice(js.indexOf('function binaryCorners'),js.indexOf('function drawTree'));
const {binaryCorners}=await import('data:text/javascript,'+encodeURIComponent('export '+packed));
console.log('generation,cells,median_ms,corners');
for(const t of [100,1000,10000,25000,50000,100000]){
  const bits=Uint8Array.from({length:2*t+1},(_,i)=>Number((i*i+5*i+2)%19<9));
  const durations=[];
  let corners;
  for(let j=0;j<5;j++){
    const start=performance.now();
    corners=binaryCorners(bits,t-8,t+9);
    durations.push(performance.now()-start);
  }
  console.log([t,bits.length,durations.sort((a,b)=>a-b)[2].toFixed(3),corners.join('')].join(','));
}
