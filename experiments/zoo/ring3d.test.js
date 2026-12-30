// Run with: node experiments/zoo/ring3d.test.js
// Every gate circuit must settle to its rule on all 8 neighbourhoods. Eight rules are also run on sampled full rows.
const {ringCircuit,ringLast,ringGlitch}=require('./ring3d.js'),assert=require('assert');
const next=(R,x)=>{let v=0;for(let i=0;i<16;i++)v|=(R>>((x>>(i+15)%16&1)<<2|(x>>i&1)<<1|x>>(i+1)%16&1)&1)<<i;return v};
for(let R=0;R<256;R++){const C=ringCircuit(R);for(let p=0;p<8;p++){let x=(p>>2&1)<<4|(p>>1&1)<<5|(p&1)<<6;assert.equal(ringLast(C,0,x,2,5),R>>p&1,`rule ${R}`)}}
for(const R of [0,30,46,105,110,150,232,255]){const C=ringCircuit(R);for(let x=0;x<65536;x+=7){let v=0;for(let i=0;i<16;i++)v|=ringLast(C,0,x,2,i)<<i;assert.equal(v,next(R,x))}}
// Rule 30 must be the circuit on loop.html, left XOR (cell OR right), with the same glitches.
const C=ringCircuit(30);assert.deepEqual([C.mid,C.single,C.last],[[{op:'OR',mask:3}],[4],'XOR']);
let prev=1<<8,now=next(30,prev);const b=(x,i)=>x>>(i+16)%16&1;
for(let t=0;t<500;t++){for(let i=0;i<16;i++){const o=x=>b(x,i)|b(x,i+1),a=b(prev,i-1)^o(prev),m=b(now,i-1)^o(prev),z=b(now,i-1)^o(now);assert.equal(ringGlitch(C,prev,now,i),a!==m&&m!==z)}prev=now;now=next(30,now)}
console.log('All 256 circuits match their rules. Rule 30 matches the circuit loop.');
