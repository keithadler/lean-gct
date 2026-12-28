// Exercise the same parser and polynomial engine embedded in the offline page.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const generations = JSON.parse(readFileSync(new URL("../widget/Rule30.json",import.meta.url),"utf8"));
const code = "const generations="+JSON.stringify(generations)+";"+readFileSync(new URL('../widget/Circuit.js',import.meta.url),'utf8')
  .split('function drawTree')[0].split("from 'react';")[1];
const {examples,parse,run,compile,slice,evaluate,cornerJobs,blend,binaryCorners} = await import('data:text/javascript,' +
  encodeURIComponent(code+'\nexport {examples,parse,run,compile,slice,evaluate,cornerJobs,blend,binaryCorners}'));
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

// Check all 2,728 neighborhoods against Lean, including the packed expansion.
// Fold like monomials before evaluating the raw 25,087-term polynomial.
for(const [i,{source,bits}] of generations.entries()){
  const t=parse(source),names=[...new Set(source.match(/[a-z]/g))];
  const raw=i<3?compile(t):null,squarefree=compile(t,true);
  assert.equal(squarefree.length,[7,25,101,369,1757][i]);
  assert.equal(names.length,3+2*i);
  assert.equal(bits.length,2**names.length);
  if(raw){
    const collapsed=new Map();
    for(const [k,c] of raw){
      const key=[...new Set(k)].join("");
      collapsed.set(key,(collapsed.get(key)||0n)+c);
    }
    assert.deepEqual(new Map([...collapsed].filter(([,v])=>v!==0n)),new Map(squarefree));
  }else assert.throws(()=>compile(t),/Only multilinear/);
  const env=Object.fromEntries(names.map((v,k)=>[v,(k+1)/16]));
  for(let u=0;u<names.length;u++)for(let v=0;v<u;v++){
    const x=names[u],y=names[v];
    const result=slice(squarefree,env,x,y)(env[x],env[y]);
    assert.ok(Math.abs(result-evaluate(squarefree,env))<1e-10);
  }
  for(const [k] of squarefree)assert.equal(k.length,new Set(k).size);
  for(let j=0;j<bits.length;j++){
    const word=(bits.length-1-j).toString(2).padStart(names.length,"0");
    const a=Object.fromEntries(names.map((v,k)=>[v,+word[k]]));
    assert.equal(run(t,a),Number(bits[j]));
    let p=0n;
    term: for(const [key,c] of squarefree){
      for(const v of key)if(!a[v])continue term;
      p+=c;
    }
    assert.equal(p,BigInt(bits[j]));
  }
  if(raw)for(const m of [0,1,2]){
    const x=Object.fromEntries(names.map((v,j)=>[v,BigInt((m+j)%3)]));
    const exact=q=>q.v?x[q.v]:q.op==="or"?or(exact(q.a),exact(q.b)):xor(exact(q.a),exact(q.b));
    const or=(a,b)=>a+b-a*b,xor=(a,b)=>a+b-2n*a*b;
    const p=raw.reduce((v,[k,c])=>v+[...k].reduce((z,key)=>z*x[key],c),0n);
    assert.equal(p,exact(t));
  }
  console.log("Generation",i+1,"passed",bits.length,"vertices,",raw?.length??"skipped","gate terms,",squarefree.length,"multilinear terms.");
}

// The slice engine uses neither circuits nor table expansion.
function corners(p,axes){
  const job=cornerJobs(p,axes);
  for(;;){const part=job.next();if(part.done)return part.value}
}
function close(x,y){assert.ok(Math.abs(x-y)<1e-11,x+" vs "+y)}
for(const [i,{source}] of generations.entries()){
  const names=[...new Set(source.match(/[a-z]/g))],terms=compile(parse(source),true);
  const p=names.map((_,j)=>(j+1)/15);
  const env=Object.fromEntries(names.map((v,j)=>[v,p[j]]));
  for(let x=0;x<p.length;x++)for(let y=0;y<p.length;y++)if(x!==y){
    const c=corners(p,[x,y]);
    for(let k=0;k<4;k++)close(c[k],evaluate(terms,{...env,[names[x]]:k&1,[names[y]]:k>>1}));
    close(blend(c,p[x],p[y]),evaluate(terms,env));
  }
}
// Independent reference implementation, updating actual rows of bits.
function center(row){
  while(row.length>1)row=row.slice(1,-1).map((v,i)=>row[i]^(v|row[i+2]));
  return row[0];
}
function reference(p){
  const i=p.findIndex(v=>v!==0&&v!==1);
  if(i<0)return center(p);
  const q=p.slice();q[i]=0;
  const lo=reference(q);q[i]=1;
  return lo*(1-p[i])+reference(q)*p[i];
}
for(let t=6;t<=12;t++){
  const n=2*t+1;
  for(let j=0;j<n;j++){
    const p=Array.from({length:n},(_,k)=>((k+3*j+1)**2%13)<6?0:1);
    const axes=[j,(j+3)%n,(j+5)%n];
    for(let k=0;k<6;k++)p[(j+k*2)%n]=(k+1)/9;
    const c=corners(p,axes);
    c.forEach((z,k)=>{
      const q=p.slice();axes.forEach((v,i)=>q[v]=(k>>i)&1);
      close(z,reference(q));
    });
  }
}
const dense=Array.from({length:25},(_,i)=>.15+.03*i);
const a=corners(dense,[5,9]),b=corners(dense,[5,9,19]);
a.forEach((z,i)=>close(z,(1-dense[19])*b[i]+dense[19]*b[i+4]));
close(blend(a,dense[5],dense[9]),blend(corners(dense,[0,24]),dense[0],dense[24]));
console.log("Slice comparisons, independent row simulation and dense generation 12 passed.");

// Compare packed updates with the cell-by-cell simulator, especially across
// 32-bit word boundaries, and cover every axis position at generation 100.
for(const t of [1,5,12,13,15,16,17,31,32,33,63,64,100,127,128]){
  const n=2*t+1;
  for(let x=0;x<n;x++){
    const y=(x+Math.min(n-1,31))%n;
    const bits=Array.from({length:n},(_,i)=>Number((i*i+7*x+5*i)%17<8));
    const corners=binaryCorners(bits,x,y);
    for(let k=0;k<4;k++){
      bits[x]=k&1;bits[y]=k>>1;
      assert.equal(corners[k],center(bits),"generation "+t+" axes "+x+","+y);
    }
  }
}
// Cross-check large rows with arbitrary-precision integers and opposite bit order.
for(const t of [100,1000,10000]){
  const bits=Array.from({length:2*t+1},(_,i)=>Number((i*i+5*i+2)%19<9));
  const x=t-8,y=t+9;
  const c=binaryCorners(bits,x,y);
  for(let k=0;k<4;k++){
    bits[x]=k&1;bits[y]=k>>1;
    let row=BigInt("0b"+bits.join(""));
    for(let j=0;j<t;j++)row=(row>>2n)^((row>>1n)|row);
    assert.equal(c[k],Number(row&1n));
  }
  assert.deepEqual(binaryCorners(new Uint8Array(2*t+1),0,2*t),[0,1,1,0]);
}
console.log("Packed corners passed individual-cell and BigInt comparisons through 10,000.");
