// Standalone dense integer benchmark. No gate expressions or monomial strings.
// Run with node scripts/scale.mjs [maximum generation].
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const reference=JSON.parse(readFileSync(new URL('../widget/Rule30.json', import.meta.url)));
const max=Number(process.argv[2]??10);
if(!Number.isInteger(max)||max<1||max>12)throw Error("Choose a generation from 1 to 12.");
console.log("generation,inputs,vertices,terms,degree,maxAbsCoefficient,ms");
for(let t=1;t<=max;t++){
  const n=2*t+1, size=2**n;
  const start=performance.now();
  // Leftmost cell is the high bit. At each step discard two boundary cells.
  const a=new Int32Array(size);
  for(let mask=0;mask<size;mask++){
    let row=mask;
    for(let j=0;j<t;j++)row=(row>>>2)^((row>>>1)|row);
    a[mask]=row&1;
  }
  if(t<=reference.length)assert.equal(a.slice().reverse().join(""),reference[t-1].bits);
  // Subset Möbius transform. All partial differences fit signed 32 bits here.
  for(let bit=1;bit<size;bit*=2)
    for(let base=0;base<size;base+=2*bit)
      for(let i=base+bit;i<base+2*bit;i++)a[i]-=a[i-bit];
  let count=0,degree=0,peak=0;
  for(let i=0;i<size;i++)if(a[i]){
    count++;
    let d=0;
    for(let k=i;k;k&=k-1)d++;
    degree=Math.max(degree,d);peak=Math.max(peak,Math.abs(a[i]));
  }
  console.log([t,n,size,count,degree,peak,(performance.now()-start).toFixed(2)].join(","));
}
