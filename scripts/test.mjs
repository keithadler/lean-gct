// Exercise the same parser and polynomial engine embedded in the offline page.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const generations = JSON.parse(readFileSync(new URL("../widget/Rule30.json",import.meta.url),"utf8"));
const code = "const generations="+JSON.stringify(generations)+";"+readFileSync(new URL('../widget/Circuit.js',import.meta.url),'utf8')
  .split('function drawTree')[0].split("from 'react';")[1];
const {examples,parse,run,compile,slice,evaluate} = await import('data:text/javascript,' +
  encodeURIComponent(code+'\nexport {examples,parse,run,compile,slice,evaluate}'));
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
