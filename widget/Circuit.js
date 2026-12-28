import * as React from 'react';

// Parse expressions without evaluating user-provided JavaScript.
const examples = {
  "Rule 30": "l XOR (c OR r)", "XOR": "x XOR y", "Half adder · carry": "x AND y",
  "Majority": "(x AND y) OR (z AND (x XOR y))", "Multiplexer": "(s AND x) OR (NOT s AND y)",
  "Repeated input": "(x XOR y) AND (x OR y)"
};
function parse(src) {
  if(src.length>320&&!generations.some(g=>g.source===src)) throw Error("Limit the expression to 320 characters.");
  const t=src.toLowerCase().match(/and|xor|not|or|[^\s]/g)||[];
  let i=0;
  function atom(){
    const v=t[i++];
    if(v==="("){const x=expr(1); if(t[i++]!==")")throw Error("Missing closing parenthesis.");return x}
    if(["not","!","¬","~"].includes(v))return {op:"not",a:atom()};
    if(!v||!/^[a-z01]$/.test(v))throw Error("Expected a letter, 0, 1 or a parenthesized input.");
    return {v};
  }
  const names={"&":"and","∧":"and","^":"xor","⊕":"xor","|":"or","∨":"or"};
  function expr(min){
    let a=atom();
    while(i<t.length){
      const op=names[t[i]]||t[i],p=({or:1,xor:2,and:3})[op];
      if(!p||p<min)break;
      i++;a={op,a,b:expr(p+1)};
    }
    return a;
  }
  const root=expr(1);
  if(i<t.length)throw Error("Unexpected “"+t[i]+"”. Put a gate between inputs.");
  return root;
}
function run(t,x) {
  if(t.v)return Number(t.v in x ? x[t.v]:t.v);
  const a=run(t.a,x);
  if(!t.b)return 1-a;
  const b=run(t.b,x);
  return t.op==="and"?a*b:t.op==="or"?a+b-a*b:a+b-2*a*b;
}
// A sorted string represents the variables of a monomial, including repetitions.
// At t=3 there are 27 leaves and seven distinct inputs. Encode each
// exponent as a base-32 digit, so adding keys multiplies monomials
// without carries. Keep coefficients exact, even before cancellation.
function expandThird(t){
  const letters="abcdelr";
  function rec(t){
    if(t.v)return new Map([[32**letters.indexOf(t.v),1n]]);
    const a=rec(t.a),b=rec(t.b),p=new Map(a),factor=t.op==="xor"?-2n:-1n;
    function add(k,c){
      const z=(p.get(k)||0n)+c;
      if(z)p.set(k,z);else p.delete(k);
    }
    for(const [k,c] of b)add(k,c);
    for(const [u,x] of a)for(const [v,y] of b)add(u+v,factor*x*y);
    return p;
  }
  return [...rec(t)].map(([k,c])=>{
    let key="";
    for(const v of letters){key+=v.repeat(k%32);k=Math.floor(k/32)}
    return [key,c];
  }).sort(([a],[b])=>a.length-b.length||a.localeCompare(b));
}
const ruleTrees=generations.map(g=>parse(g.source));
// Tables arrive in descending binary order. The subset Möbius transform
// computes multilinear coefficients directly, with no gate expansion.
function fromTable(bits,names){
  if(bits.length!==2**names.length)throw Error("Inconsistent truth table");
  const c=Array.from(bits,BigInt).reverse();
  for(let bit=1;bit<c.length;bit*=2)
    for(let mask=0;mask<c.length;mask++)if(mask&bit)c[mask]-=c[mask-bit];
  const terms=[];
  for(let mask=0;mask<c.length;mask++)if(c[mask]){
    const key=names.filter((_,j)=>mask&(1<<(names.length-1-j))).sort().join("");
    terms.push([key,c[mask]]);
  }
  return terms.sort(([a],[b])=>a.length-b.length||a.localeCompare(b));
}
const cells=generations.map(g=>[...new Set(g.source.match(/[a-z]/g))]);
const reducedTrees=generations.map((g,i)=>fromTable(g.bits,cells[i]));
function evaluate(terms,env){
  let sum=0;
  for(const [key,c] of terms){
    let v=Number(c);
    for(const letter of key)v*=env[letter];
    sum+=v;
  }
  return sum;
}
// With all other variables fixed, a multilinear polynomial is bilinear
// plus affine terms. Its four corner values determine the entire slice.
function slice(terms,env,ax,ay){
  const at=(x,y)=>evaluate(terms,{...env,[ax]:x,[ay]:y});
  const a=at(0,0),b=at(1,0),c=at(0,1),d=at(1,1);
  return (x,y)=>(1-y)*((1-x)*a+x*b)+y*((1-x)*c+x*d);
}
function generationOf(t){
  const key=JSON.stringify(t);
  return 1+ruleTrees.findIndex(q=>JSON.stringify(q)===key);
}
function compile(t,reduce=false){
  const n=generationOf(t);
  if(n&&reduce)return reducedTrees[n-1];
  if(n>3)throw Error("Only multilinear mode is available for generations 4 and 5.");
  if(n===3)return expandThird(t);
  let budget=60000;
  function rec(t){
    if(t.v)return new Map(t.v==="0"?[]:[[t.v==="1"?"":t.v,1n]]);
    const a=rec(t.a), b=t.b&&rec(t.b),p=new Map();
    function add(k,c){
      if(--budget<0||p.size>350)throw Error("Expansion too large. Try a smaller circuit.");
      const z=(p.get(k)||0n)+c;
      if(z)p.set(k,z);else p.delete(k);
    }
    if(!b){add("",1n);for(const [k,c] of a)add(k,-c);return p}
    if(t.op!=="and")for(const q of [a,b])for(const [k,c] of q)add(k,c);
    const m=t.op==="and"?1n:t.op==="xor"?-2n:-1n;
    for(const [u,x] of a)for(const [v,y] of b){
      const k=[...u,...v].sort();
      add((reduce?[...new Set(k)]:k).join(""),m*x*y)
    }
    return p;
  }
  return [...rec(t)].sort(([a],[b])=>a.length-b.length||a.localeCompare(b));
}
function polynomial(p){
  return p.map(([k,c],i)=>{
    const a=c<0n?-c:c;
    const term=k.replace(/(.)\1*/g,s=>s[0]+(s.length===1?"":String(s.length).replace(/\d/g,n=>"⁰¹²³⁴⁵⁶⁷⁸⁹"[n])));
    return (c<0n?(i?" − ":"−"):i?" + ":"")+(k&&a===1n?"":String(a))+term;
  }).join("")||"0"
}
// The same intermediate cell can feed three successors.
function drawCone(names,values,el,reduced){
  // In multilinear mode evaluate each dependency cone from the original
  // inputs. Feeding fractional intermediate values back into XOR would
  // reintroduce powers of shared variables.
  function evaluateWindow(step,index){
    const inputs=names.slice(index,index+2*step+1);
    const canonical=cells[step-1];
    const env=Object.fromEntries(inputs.map((v,i)=>[canonical[i],values[v]]));
    return evaluate(reducedTrees[step-1],env);
  }
  const w=names.length*41,h=20*(names.length+1);
  let row=names.map(v=>values[v]),lines="",nodes="";
  for(let step=0;row.length;step++){
    row.forEach((z,i)=>{
      const x=20.5+41*(i+step),y=20+40*step;
      if(step)for(const delta of [-41,0,41])
        lines+='<path d="M'+x+' '+y+'l'+delta+' -40" stroke="#526785"/>';
      const text=step?Number(z.toFixed(2)).toString().replace(/^0[.]/,"."):names[i];
      nodes+='<circle cx="'+x+'" cy="'+y+'" r="16" fill="'+(step?'#1c3147':'#122334')+
        '" stroke="'+(step?'#7c9cd1':'#64ebc5')+'"/><text text-anchor="middle" x="'+x+
        '" y="'+(y+4)+'" fill="#dffbf9" font-size="12">'+text+'</text>';
    });
    row=row.slice(1,-1).map((v,i)=>reduced?evaluateWindow(step+1,i):run(ruleTrees[0],{l:row[i],c:v,r:row[i+2]}));
  }
  el.innerHTML='<svg style="display:block;margin:auto;max-width:100%" width="'+w+'" viewBox="0 0 '+w+' '+h+'">'+lines+nodes+'</svg>';
}
// For dense slices, cache the last eight Rule 30 updates on 17 bits.
// Never allocate a generation-12 table. Sparse slices run the steps directly.
let tail8;
function tailLookup(){
  if(!tail8){
    tail8=new Uint8Array(1<<17);
    for(let i=0;i<tail8.length;i++){
      let row=i;
      for(let k=0;k<8;k++)row=(row>>>2)^((row>>>1)|row);
      tail8[i]=row&1;
    }
  }
  return tail8;
}
function weightedRows(base,lo,t,tail){
  let sum=0;
  for(let j=0;j<lo.n;j++){
    let bits=base|lo.rows[j];
    for(let s=0;s<t;s++)bits=(bits>>>2)^((bits>>>1)|bits);
    sum+=lo.w[j]*(tail?tail[bits&131071]:bits&1);
  }
  return sum;
}

// Multilinear extension = expectation over independent Bernoulli inputs.
// Keep 2 axes free, plus an optional third for repeated slider movement.
// Yield bounded chunks so rotation, new requests and cancellation stay live.
function* cornerJobs(prob,axes){
  const t=(prob.length-1)/2, leftAxis=axes.indexOf(0);
  let fixed=0;
  const masks=[],weights=[];
  for(let j=1;j<prob.length;j++){
    if(axes.includes(j))continue;
    const mask=1<<(2*t-j),p=prob[j];
    if(p===1)fixed|=mask;
    else if(p!==0){masks.push(mask);weights.push(p)}
  }
  // Rule 30 is left-permutive. Flipping the leftmost cell flips
  // the result, since only the left parent can depend on that cell.
  const out=[];
  // Split the active bits in half. Only the two short lists of partial
  // assignments are stored (at most 2 × 2,048 even at generation 12).
  function half(start,end){
    const n=1<<(end-start),rows=new Uint32Array(n),w=new Float64Array(n);
    w[0]=1;
    for(let i=start;i<end;i++){
      const bit=1<<(i-start);
      for(let j=0;j<bit;j++){
        rows[j+bit]=rows[j]|masks[i];
        w[j+bit]=w[j]*weights[i];
        w[j]*=1-weights[i];
      }
    }
    return {n,rows,w};
  }
  const mid=masks.length>>1,lo=half(0,mid),hi=half(mid,masks.length);
  const tail=t>8&&masks.length>=17?tailLookup():null;
  const steps=tail?t-8:t;
  function* chunks(row){
    let sum=0;
    for(let i=0;i<hi.n;i++){
      const base=row|hi.rows[i];
      sum+=hi.w[i]*weightedRows(base,lo,steps,tail);
      if(((i+1)*lo.n)%16384===0)yield;
    }
    return Math.min(1,Math.max(0,sum));
  }
  for(let k=0;k<1<<axes.length;k++){
    if(leftAxis>=0&&(k&(1<<leftAxis))){
      out.push(1-out[k^(1<<leftAxis)]);
      continue;
    }
    const p=leftAxis<0?prob[0]:0;
    if(p===.5){out.push(.5);continue}
    let row=fixed;
    axes.forEach((j,i)=>{if(k&(1<<i))row|=1<<(2*t-j)});
    const z=yield* chunks(row);
    out.push((1-p)*z+p*(1-z));
  }
  return out;
}
function blend(c,x,y){
  return (1-y)*((1-x)*c[0]+x*c[1])+y*((1-x)*c[2]+x*c[3]);
}
function sliceFormula([a,b,c,d]){
  const parts=[];
  for(const [coef,key] of [[a,""],[b-a,"x"],[c-a,"y"],[a-b-c+d,"xy"]]){
    const m=Number(Math.abs(coef).toFixed(7));
    if(!m)continue;
    parts.push((coef<0?(parts.length?" − ":"−"):parts.length?" + ":"")+
      (key&&m===1?"":String(m))+key);
  }
  return "P "+([a,b,c,d].every(z=>z===0||z===1)?"= ":"≈ ")+(parts.join("")||"0");
}

// Boolean slice: four deterministic light cones, no truth table.
// Cell 0 (the far left) is the low bit of word 0. After each update
// the new first cell is one position further right in the original row.
function binaryCorners(bits,x,y){
  const n=bits.length,t=(n-1)/2;
  if(!Number.isInteger(t)||x===y||![x,y].every(k=>Number.isInteger(k)&&k>=0&&k<n))
    throw Error("Expected an odd width and two distinct axes");
  const initial=new Uint32Array(Math.ceil(n/32)+1);
  for(let i=0;i<n;i++){
    if(i===x||i===y)continue;
    if(bits[i]!==0&&bits[i]!==1)throw Error("Non-axis cells must be bits");
    initial[i>>>5]|=bits[i]<<(i&31);
  }
  const out=[],row=new Uint32Array(initial.length);
  for(let k=0;k<4;k++){
    row.set(initial);
    row[x>>>5]|=(k&1)<<(x&31);
    row[y>>>5]|=(k>>1)<<(y&31);
    for(let w=n-2;w>0;w-=2){
      const count=(w+31)>>>5;
      for(let j=0;j<count;j++){
        const a=row[j],b=row[j+1];
        row[j]=a^((a>>>1)|(b<<31)|(a>>>2)|(b<<30));
      }
    }
    out.push(row[0]&1);
  }
  return out;
}

function drawTree(root,el){
  let rows=0,lines="",nodes="";
  function visit(t){
    const a=t.a&&visit(t.a),b=t.b&&visit(t.b);
    const x=a?Math.max(a.x,b?.x||0)+96:24,y=b?(a.y+b.y)/2:a?a.y:20+rows++*41;
    for(const q of [a,b])if(q)lines+=`<path d="M${q.x} ${q.y} H${x-49} V${y+(b?(q===a?-7:7):0)} H${x}" fill="none" stroke="#4b607b" stroke-width="1.6"/>`;
    const w=a?60:34;
    nodes+=`<rect x="${x-w/2}" y="${y-15}" width="${w}" height="30" rx="${a?7:15}" fill="${a?'#20334b':'#122334'}" stroke="${a?'#6882ae':'#49bda7'}"/>
    <text x="${x}" y="${y+5}" fill="${a?'#e3eaf7':'#80f1cf'}" text-anchor="middle" font-size="14">${t.v||t.op.toUpperCase()}</text>`;
    return {x,y}
  }
  const q=visit(root);
  el.innerHTML=`<svg width="${q.x+110}" height="${rows*41}" style="display:block;margin:auto" xmlns="http://www.w3.org/2000/svg">${lines}<path d="M${q.x+15} ${q.y}h50" stroke="#64ebc5"/>${nodes}<text fill="#64ebc5" x="${q.x+70}" y="${q.y+5}">P</text></svg>`;
}

function mount(host,initial=examples["Rule 30"]){
  const root=host.shadowRoot||host.attachShadow({mode:"open"});
  root.innerHTML=`<style>
  *{box-sizing:border-box} :host{display:block;min-width:0;color-scheme:dark}
  main{--mint:#70edca;--line:#28364a;color:#eaf2ff;font:14px/1.45 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;background:#0d1624;border:1px solid var(--line);border-radius:18px;overflow:hidden;container-type:inline-size}
  header,.row,.bar,.tools{display:flex;align-items:center;gap:9px;flex-wrap:wrap}
  header{padding:19px 22px;border-bottom:1px solid var(--line);background:#111e2f}
  h1{font-size:19px;font-weight:650;letter-spacing:-.55px;margin:0;flex:1;min-width:170px}
  .logo{width:32px;height:32px;margin-right:3px}
  .split{display:grid;grid-template-columns:minmax(295px,33%) 1fr}
  aside,article{min-width:0;padding:21px}aside{border-right:1px solid var(--line)}
  article{background:radial-gradient(ellipse at 50% 43%,#192a40,#0b1421 73%)}
  section+section{border-top:1px solid var(--line);margin-top:18px;padding-top:17px}
  label,.label{color:#9fb4cc;font-size:11px;font-weight:650;letter-spacing:1.35px;text-transform:uppercase}
  .bar{justify-content:space-between;margin-bottom:10px}
  button,select,input{font:inherit;color:inherit;border:1px solid #364962;background:#162539;border-radius:7px;padding:7px 10px;max-width:100%}
  button,select{cursor:pointer;font-size:13px}button:hover,select:hover{border-color:#76b9c3}
  button[aria-pressed=true],button.primary{color:#0a2226;background:var(--mint);border-color:transparent;font-weight:600}
  :focus-visible{outline:2px solid var(--mint);outline-offset:3px}
  input[type=text]{font:15px ui-monospace,monospace;flex:1;min-width:105px;background:#09111c;height:36px}
  input[type=range]{flex:1;min-width:95px;accent-color:var(--mint);padding:0;margin:0}
  .sub,summary{font-size:12px;color:#9db0c6}summary{cursor:pointer;margin-top:8px}
  [hidden]{display:none!important}
  #gen{margin:14px 0 0}#gen button{padding:4px 9px}#gen{gap:5px}#mode:disabled{opacity:1}#rows.long{grid-template-columns:repeat(auto-fit,minmax(135px,1fr))}#rows.long button{font-size:11px}
  #verified summary{color:var(--mint);font-size:12px}
  header a{font-size:13px;color:var(--mint);text-underline-offset:3px}
  #verified a{color:#94c6ff}#verified p{margin:5px 0}
  #rows.wide{grid-template-columns:repeat(auto-fit,minmax(108px,1fr))}
  #error{color:#ffac98;margin-top:6px}#tree{overflow:auto;margin:14px auto 0;max-height:226px;font-family:ui-monospace,monospace}
  #poly{font:italic 20px/1.48 Georgia,serif;letter-spacing:.35px;color:var(--mint);max-height:140px;overflow:auto;overflow-wrap:anywhere;margin:6px 0 10px}
  #map{display:block;width:100%;height:clamp(330px,42cqw,540px);cursor:grab;touch-action:none}#map:active{cursor:grabbing}
  .tools{gap:6px}.tools button{padding:6px 10px}
  #vars{display:grid;gap:14px;margin:15px 0 4px}
  .slider{display:flex;align-items:center;gap:12px}
  .slider span{font-family:Georgia,serif;font-size:17px;font-style:italic;min-width:45px}
  output,.mono{font:13px ui-monospace,monospace;font-variant-numeric:tabular-nums}
  .tray{background:#111f30;border:1px solid var(--line);border-radius:11px;padding:15px}
  .tray select{padding:4px 7px}
  .legend{display:flex;align-items:center;gap:7px;font-size:12px;color:#aebfd2}
  .legend i{width:94px;height:7px;border-radius:4px;background:linear-gradient(90deg,#6355c8,#308edb,#36d8c0,#ffe48c)}
  #rows{display:grid;grid-template-columns:repeat(auto-fit,minmax(65px,1fr));gap:6px;max-height:149px;overflow:auto}
  #rows button{font:12px ui-monospace,monospace;padding:7px 3px;white-space:nowrap}
  #rows b{color:var(--mint)}#rows .chosen{border-color:var(--mint);background:#19393e}
  #strip{width:100%;height:80px;display:block;margin-top:12px;image-rendering:pixelated}
  #value{font:italic 21px Georgia,serif;color:#ffe48c}
  .spacer{flex:1}.hint{margin:-2px 0 16px;justify-content:space-between}
  @container(min-width:1000px){#corners{grid-template-columns:repeat(4,1fr)}#corners button{padding:14px 2px}}
  @container(max-width:780px){.split{display:flex;flex-direction:column}aside{display:contents}.split>article,aside>section{padding:14px!important;margin:0!important}section:nth-child(n+3){order:3}header{padding:12px}#tree{max-height:124px}#map{height:340px}.tray{padding:11px}.hint{margin-top:6px}}
  #gen{display:grid;grid-template-columns:repeat(6,1fr)}
  #gen .label{grid-column:1/-1;margin-bottom:4px}
  #bank{display:grid;grid-template-columns:repeat(5,1fr);gap:5px;margin:10px 0}
  #bank button{background:linear-gradient(to top,#1f5054 var(--p),#122237 var(--p));padding:5px 0;min-width:0;font:13px ui-monospace,monospace}
  #bank button[aria-pressed=true]{border-color:var(--mint);color:var(--mint)}
  #bank small{display:block;font-size:10px;margin-top:3px;color:#a0c9d7}
  #cornerPanel{margin-top:18px}#corners{display:grid;grid-template-columns:1fr 1fr;gap:6px}
  #corners button{font:12px ui-monospace,monospace;padding:8px 2px}
  #cellPanel{margin-top:16px}
  #cellPanel .slider{margin:12px 0}
  #cellLabel{min-width:60px}
  #cellPanel button{padding:5px 8px}
  #gen button{min-width:0}
  #jump,#setAxes,.bitNav{display:flex;align-items:center;gap:7px;flex-wrap:wrap;margin:9px 0}
  #jump input,#offset,#setAxes input{width:82px;padding:6px 4px;font:13px ui-monospace,monospace}
  #quick{display:grid;grid-template-columns:repeat(5,1fr);gap:5px}
  #quick button{padding:5px 0}
  #bitGrid{display:grid;grid-template-columns:repeat(7,1fr);gap:4px;margin:8px 0}
  #bitGrid button{padding:5px 0;min-width:0;font:13px ui-monospace,monospace}
  #bitGrid small{display:block;font-size:10px;opacity:.8;margin-bottom:5px}
  #bitGrid .target{border-color:#ffe48c}
  #bitGrid button:disabled{color:#ffe48c;background:#433621}
  #bitLine{width:100%;height:22px;cursor:crosshair;display:block}
  #axisError{color:#ffac98}#setAxes{margin:0}
  #quick button[aria-pressed=true]{font-weight:700}
  </style>
  <main>
  <header><svg class="logo" viewBox="0 0 32 32" fill="none" stroke="#70edca" stroke-width="1.7"><path d="M2 9 16 2l14 7-14 7zM2 16l14 7 14-7M2 23l14 7 14-7"/></svg>
  <h1>Circuit → Polynomial</h1><a href="https://keithadler.github.io/lean-gct/circuits.html" target="_blank" rel="noopener">Circuits over time ↗</a><a href="https://keithadler.github.io/lean-gct/shapes.html" target="_blank" rel="noopener">Rule 30 frequencies ↗</a><select id="demo" aria-label="Examples"></select></header>
  <div class="split"><aside>
  <section><div class="bar"><label for="src">Boolean circuit</label></div>
  <form class="row"><input type="text" id="src" spellcheck="false" autocomplete="off"><button class="primary">Plot</button></form>
  <div role="alert" id="error"></div>
  <details><summary>Input syntax</summary>Use single letters, 0, 1, parentheses and NOT (!), AND (&amp;), XOR (^), OR (|), in that precedence order. Up to 8 inputs.</details>
  <div id="gen" class="row"><span class="label">Generations 1–12</span>${Array.from({length:12},(_,i)=>'<button>'+(i+1)+'</button>').join("")}</div>
  <div id="large" hidden>
  <form id="jump"><label for="steps">Generation</label><input id="steps" type="number" min="1" max="10000" required><button>Go</button></form>
  <div id="quick"><button>25</button><button>50</button><button>100</button><button>1000</button><button>10000</button></div></div>
  <div id="cellPanel" hidden>
  <div class="bar"><span class="label" id="cellCount"></span><button id="mix">Random bits</button><button id="clear">Reset inputs</button></div>
  <div id="boolean" hidden>
  <canvas id="bitLine" width="800" height="42" aria-label="Initial row. Click to navigate."></canvas>
  <div class="bitNav"><button id="prev" aria-label="Previous cells">‹</button><span id="range" class="mono"></span><button id="next" aria-label="Next cells">›</button><span class="spacer"></span><label for="offset">Find</label><input type="number" id="offset"></div>
  <div id="bitGrid"></div>
  <div class="sub">Click a bit to flip it. Jump using the strip or an offset from center 0. Only X and Y vary continuously.</div></div>
  <div id="fractional"><div id="bank"></div>
  <div class="slider"><label for="probe" id="cellLabel"></label><input id="probe" type="range" min="0" max="1" step=".01"><output id="probeValue"></output></div>
  <div class="sub">Select a cell to adjust it. Offsets count from the center cell 0. Choose the two axes below the plot.</div></div></div>
  <div id="tree"></div><div id="coneNote" class="sub"></div></section>
  <section><div class="bar"><span class="label" id="polyTitle">Polynomial</span><button id="copy">Copy</button></div>
  <div id="poly"></div><div class="row"><select id="mode" aria-label="Polynomial form"><option>Gate expansion</option><option>Multilinear</option></select><span class="sub" id="degree"></span></div>
  <details id="verified" class="sub"><summary>✓ Lean-verified translation</summary>
  <p id="scope"></p><a id="proof" target="_blank" rel="noopener">Read the proof ↗</a></details>
  <div class="sub" id="explain" style="margin-top:9px"></div></section>
  <section id="truth"><div class="bar"><span class="label">Truth table</span><span class="mono" id="order"></span></div>
  <div id="rows"></div><div class="sub" style="margin-top:9px">Select a row to inspect its point.</div></section>
  <section id="history"><div class="bar"><span class="label">Rule 30</span><span class="sub">32 generations</span></div><canvas id="strip" width="97" height="32"></canvas></section>
  </aside>
  <article><div class="bar"><span class="label">3D surface</span><div class="tools">
  <button id="spin" aria-pressed="false">↻ Spin</button><button id="minus" aria-label="Zoom out">−</button><button id="plus" aria-label="Zoom in">+</button><button id="reset">Reset view</button><button id="save">PNG ↓</button></div></div>
  <canvas id="map" tabindex="0" aria-label="Polynomial surface. Drag or use arrow keys to rotate."></canvas>
  <div class="row hint"><span class="sub">Drag to rotate · Scroll to zoom</span><div class="legend">0<i></i>1</div></div>
  <div class="tray"><div class="row"><div class="row" id="selectAxes"><label for="ax">X</label><select id="ax"></select><label for="ay">Y</label><select id="ay"></select></div>
  <form id="setAxes" hidden><label for="bx">X</label><input id="bx" type="number" required><label for="by">Y</label><input id="by" type="number" required><button>Set axes</button></form><span class="spacer"></span><output id="value"></output></div>
  <div id="axisError" role="alert"></div><div id="vars"></div></div><section id="cornerPanel" hidden><div class="bar"><span class="label">Slice corners</span><span class="sub">(x, y) → P</span></div><div id="corners"></div></section></article></div></main>`;
  const $=id=>root.getElementById(id);
  const canvas=$("map"),ctx=canvas.getContext("2d");
  let tree,vars,values,terms,forms,generation,ax,ay,points,angle=.39,pitch=.65,zoom=1,spin=false,frame,prev,drag;
  const options=(el,list)=>el.replaceChildren(...list.map(x=>new Option(x,x)));
  options($("demo"),[...Object.keys(examples),"Custom"]);
  const fmt=z=>String(+z.toFixed(4));
  const palette=[[99,85,200],[48,142,219],[54,216,192],[255,228,140]];
  function color(z){
    const v=Math.max(0,Math.min(1,z))*2.9999,i=Math.floor(v);
    return "rgb("+palette[i].map((a,j)=>Math.round(a+(palette[i+1][j]-a)*(v-i))).join(",")+")";
  }
  let corners,cache,jobTimer,selected,busy=false,worker=null;
  function stopJob(){
    worker?.terminate();worker=null;
    clearTimeout(jobTimer);cache=null;busy=false;
    $("save").disabled=$("copy").disabled=false;
    $("map").style.opacity="";
  }
  function resetCells(){
    for(const v of vars)values[v]=v===ax?.32:v===ay?.64:0;
    refresh();
  }
  // Large generations keep the initial bits separate from the two probes.
  // Moving an axis therefore restores the previous bit at its old location.
  let bits,focusCell=0;
  function axisSliders(){
    const dims=generation>12?[ax,ay]:Object.keys(values);
    $("vars").innerHTML=dims.map(v=>`<div class="slider"><span id="name${v}"></span><input aria-label="${v}" id="in${v}" type="range" min="0" max="1" step=".01"><output id="val${v}"></output></div>`).join("");
    for(const v of dims)$("in"+v).oninput=e=>{values[v]=+e.target.value;refresh(v!==ax&&v!==ay)};
  }
  function drawBits(){
    const start=Math.max(0,Math.min(bits.length-21,focusCell+generation-10));
    $("range").textContent=(start-generation)+" … "+(start-generation+20);
    $("offset").value=focusCell;
    $("prev").disabled=start===0;
    $("next").disabled=start+21===bits.length;
    const grid=$("bitGrid");
    grid.replaceChildren();
    for(let i=start;i<start+21;i++){
      const b=document.createElement("button"),v=String(i-generation);
      const axis=v===ax?"X":v===ay?"Y":"";
      b.innerHTML="<small>"+v+"</small><strong>"+(axis||bits[i])+"</strong>";
      b.disabled=!!axis;
      b.setAttribute("aria-label","Cell "+v+" · "+(axis||bits[i]));
      b.setAttribute("aria-pressed",String(!axis&&!!bits[i]));
      b.classList.toggle("target",+v===focusCell);
      b.onclick=()=>{bits[i]^=1;drawBits();refresh()};
      grid.append(b);
    }
    const strip=$("bitLine"),c=strip.getContext("2d"),w=strip.width;
    c.fillStyle="#101c2d";c.fillRect(0,0,w,strip.height);
    for(let i=0;i<w;i++){
      const j=Math.floor(i*bits.length/w);
      if(bits[j]){c.fillStyle="#73eac8";c.fillRect(i,8,1,26)}
    }
    c.fillStyle="#73eac844";
    c.fillRect(start*w/bits.length,0,Math.max(4,21*w/bits.length),42);
    for(const v of [ax,ay]){
      const x=Math.min(w-4,Math.max(0,(generation+Number(v)+.5)*w/bits.length-2));
      c.fillStyle="#ffe48c";c.fillRect(x,0,4,42);
    }
  }
  function setupBits(){
    bits=new Uint8Array(2*generation+1);
    focusCell=0;
    $("cellCount").textContent=bits.length.toLocaleString("en-US")+" cells";
    $("axisError").textContent="";
    for(const id of ["offset","bx","by"]){
      $(id).min=-generation;$(id).max=generation;
    }
    $("bx").value=ax;$("by").value=ay;
    function seek(n){
      focusCell=Math.max(-generation,Math.min(generation,Math.round(n)));
      drawBits();
    }
    $("prev").onclick=()=>seek(Math.max(-generation+10,focusCell)-21);
    $("next").onclick=()=>seek(Math.min(generation-10,focusCell)+21);
    $("offset").onchange=e=>seek(Number(e.target.value));
    $("bitLine").onclick=e=>seek(e.offsetX/$("bitLine").clientWidth*bits.length-generation-.5);
    $("setAxes").onsubmit=e=>{
      e.preventDefault();
      const x=String(Number($("bx").value)),y=String(Number($("by").value));
      if(x===y){$("axisError").textContent="Choose two different cell offsets.";return}
      $("axisError").textContent="";
      const u=values[ax],v=values[ay];
      ax=x;ay=y;vars=[x,y];values={[x]:u,[y]:v};
      axisSliders();drawBits();refresh();
    };
    $("clear").onclick=()=>{
      bits.fill(0);values[ax]=.32;values[ay]=.64;drawBits();refresh();
    };
    $("mix").onclick=()=>{
      for(let i=0;i<bits.length;i++)bits[i]=Math.random()<.5?0:1;
      drawBits();refresh();
    };
    drawBits();
  }
  function cellControls(){
    if(generation>12)setupBits();
    else{
      $("bank").replaceChildren();
      for(const v of vars){
        const b=document.createElement("button");
        b.innerHTML='<strong>'+v+'</strong><small></small>';
        b.onclick=()=>{selected=v;syncCells()};
        $("bank").append(b);
      }
      $("probe").oninput=e=>{
        values[selected]=+e.target.value;
        refresh(selected!==ax&&selected!==ay,selected);
      };
      $("clear").onclick=resetCells;
      $("mix").onclick=()=>{
        for(const v of vars)if(v!==ax&&v!==ay)values[v]=Math.random()<.5?0:1;
        refresh();
      };
    }
    $("corners").replaceChildren();
    for(let k=0;k<4;k++){
      const b=document.createElement("button");
      b.onclick=()=>{values[ax]=k&1;values[ay]=k>>1;refresh(false)};
      $("corners").append(b);
    }
  }
  function syncCells(){
    if(generation>12)return;
    $("cellLabel").textContent="Cell "+selected;
    $("probe").value=values[selected];
    $("probeValue").textContent=values[selected].toFixed(2);
    vars.forEach((v,i)=>{
      const b=$("bank").children[i];
      b.setAttribute("aria-pressed",v===selected);
      b.style.setProperty("--p",(100*values[v])+"%");
      b.lastChild.textContent=(v===ax?"X ":v===ay?"Y ":"")+values[v].toFixed(2);
    });
    for(const v of vars){
      $("in"+v).parentElement.hidden=v!==ax&&v!==ay;
    }
  }
  // Index in corner order 00, 10, 01, 11 with the first bit least significant.
  const shapes=["Always 0","NOR","X AND NOT Y","NOT Y","Y AND NOT X","NOT X",
    "XOR","NAND","AND","XNOR","X","Y implies X","Y","X implies Y","OR","Always 1"];
  function updateSlice(changed){
    syncCells();
    const free=changed&&changed!==ax&&changed!==ay?changed:null;
    function paint(){
      const v=cache.free?values[cache.free]:0;
      corners=cache.data.slice(0,4).map((a,k)=>cache.free?(1-v)*a+v*cache.data[k+4]:a);
      $("poly").textContent=sliceFormula(corners);
      $("value").textContent="P = "+fmt(current());
      const shape=generation>12?shapes[corners.reduce((m,z,k)=>m|(z<<k),0)]+" · ":"";
      $("degree").textContent=shape+"x = "+ax+"   ·   y = "+ay;
      $("explain").textContent=generation>12?
        "Four Boolean simulations fix the slice. The other "+(2*generation-1).toLocaleString("en-US")+" cells are bits.":
        "The other "+(vars.length-2)+" cells stay fixed. The four corner values determine this entire slice.";
      for(let k=0;k<4;k++){
        const b=$("corners").children[k];
        b.disabled=false;
        b.textContent="("+(k&1)+", "+(k>>1)+") → "+fmt(corners[k]);
      }
      busy=false;
      $("save").disabled=$("copy").disabled=false;
      $("map").style.opacity="";
      sample();draw();
    }
    if(free&&cache?.free===free){
      if(cache.data)paint();
      return;
    }
    stopJob();
    cache={free};
    if(generation>12){
      cache.data=binaryCorners(bits,generation+Number(ax),generation+Number(ay));
      paint();return;
    }
    const axes=[vars.indexOf(ax),vars.indexOf(ay)];
    if(free)axes.push(vars.indexOf(free));
    const prob=vars.map(v=>values[v]);
    const jobs=cornerJobs(prob,axes);
    function pending(){
      if(busy)return;
      busy=true;
      $("poly").textContent="Computing slice…";
      $("value").textContent="Updating…";
      $("map").style.opacity=".4";
      $("save").disabled=$("copy").disabled=true;
      for(const b of $("corners").children)b.disabled=true;
    }
    function pump(){
      const deadline=performance.now()+7;
      do{
        const part=jobs.next();
        if(part.done){
          cache.data=part.value;
          paint();
          return;
        }
      }while(performance.now()<deadline);
      pending();
      jobTimer=setTimeout(pump,0);
    }
    // Only dense slices need a worker. Restricted webviews can fall back
    // to the identical generator in short, cancellable main-thread batches.
    const active=prob.filter((v,i)=>i>0&&!axes.includes(i)&&v>0&&v<1).length;
    if(active>=16&&typeof Worker!=="undefined"){
      const task=cache;
      const code=["let tail8;",tailLookup,weightedRows,cornerJobs,
        "onmessage=({data})=>{const g=cornerJobs(data.prob,data.axes);let r;"+
        "do{r=g.next()}while(!r.done);postMessage(r.value)}"].join("\n");
      const url=URL.createObjectURL(new Blob([code],{type:"text/javascript"}));
      try{
        worker=new Worker(url);
        worker.onmessage=e=>{
          if(cache!==task)return;
          worker.terminate();worker=null;
          cache.data=e.data;paint();
        };
        worker.onerror=e=>{
          if(cache!==task)return;
          e.preventDefault();worker.terminate();worker=null;pump();
        };
        worker.postMessage({prob,axes});pending();return;
      }catch{
        worker?.terminate();worker=null;
      }finally{URL.revokeObjectURL(url)}
    }
    pump();
  }
  function sample(){
    const n=32;
    const at=generation>5?(x,y)=>blend(corners,x,y):$("mode").selectedIndex?slice(terms,values,ax,ay):
      (x,y)=>run(tree,{...values,[ax]:x,[ay]:y});
    points=Array.from({length:n+1},(_,i)=>Array.from({length:n+1},(_,j)=>{
      const x=i/n,y=j/n;
      return [x,y,at(x,y)];
    }));
  }

  function draw(){
    if(!points)return;
    const w=canvas.clientWidth,h=canvas.clientHeight;
    if(!w||!h)return;
    const d=Math.min(3,window.devicePixelRatio||1);
    if(canvas.width!==Math.round(w*d)||canvas.height!==Math.round(h*d)){
      canvas.width=Math.round(w*d);canvas.height=Math.round(h*d)
    }
    ctx.setTransform(d,0,0,d,0,0);ctx.clearRect(0,0,w,h);
    const scale=Math.min((w-63)/1.46,(h-62)/1.48)*zoom;
    const ca=Math.cos(angle),sa=Math.sin(angle),cp=Math.cos(pitch),sp=Math.sin(pitch);
    function project(x,y,z){
      x-=.5;y-=.5;z=(z-.5)*.87;
      const t=x*sa+y*ca;
      return [w/2+scale*(x*ca-y*sa),h/2-scale*(t*sp+z*cp),z*sp-t*cp];
    }
    function path(ps,stroke,width,fill){
      ctx.beginPath();for(const p of ps)ctx.lineTo(p[0],p[1]);
      if(fill){ctx.closePath();ctx.fillStyle=fill;ctx.fill()}
      ctx.strokeStyle=stroke;ctx.lineWidth=width;ctx.stroke();
    }
    function label(s,p,dx,dy,col="#c3d5e9",size=12){
      ctx.font=`500 ${size}px ui-monospace,monospace`;ctx.textAlign="center";
      ctx.lineWidth=4;ctx.strokeStyle="#0c1726";ctx.strokeText(s,p[0]+dx,p[1]+dy);
      ctx.fillStyle=col;ctx.fillText(s,p[0]+dx,p[1]+dy)
    }
    const fx=sa>0?1:0,fy=ca>0?1:0;
    for(let k=0;k<=5;k++){
      const v=k/5;
      for(const [a,b] of [[[0,v,0],[1,v,0]],[[v,0,0],[v,1,0]],[[fx,v,0],[fx,v,1]],[[v,fy,0],[v,fy,1]],[[fx,0,v],[fx,1,v]],[[0,fy,v],[1,fy,v]]])
        path([project(...a),project(...b)],k%5?"#314259":"#52647b",.85);
    }
    const left=ca>=0?0:1,back=sa>=0?1:0;
    for(const z of [0,.5,1])label(z,project(left,back,z),-19,4);
    label("P",project(left,back,1),-18,-16,"#86efd4",15);
    const grid=points.map(row=>row.map(p=>project(...p))),faces=[];
    for(let i=0;i<32;i++)for(let j=0;j<32;j++){
      const corners=[[i,j],[i+1,j],[i+1,j+1],[i,j+1]];
      const p=corners.map(([a,b])=>grid[a][b]);
      faces.push({p,depth:p.reduce((a,q)=>a+q[2],0),c:color(corners.reduce((v,[a,b])=>v+points[a][b][2]/4,0)),i,j});
    }
    faces.sort((a,b)=>a.depth-b.depth);
    for(const {p,c,i,j} of faces){
      path(p,c,1,c);
      if(i%2===0)path(sa>=0?[p[1],p[2]]:[p[0],p[3]],"#0a2b4d7a",.76);
      if(j%2===0)path(ca>=0?[p[3],p[2]]:[p[0],p[1]],"#0a2b4d7a",.76);
      if(i===(sa>=0?0:31))path(sa>=0?[p[0],p[3]]:[p[1],p[2]],"#c9fcfa",1.15);
      if(j===(ca>=0?0:31))path(ca>=0?[p[0],p[1]]:[p[2],p[3]],"#c9fcfa",1.15);
    }
    for(const [name,x,y] of [[ax,.5,1-fy],[ay,1-fx,.5]]){
      const p=project(x,y,0);
      label(name,p,Math.sign(p[0]-w/2)*10,30,"#70edca",18);
    }
    for(const t of [0,1]){
      label(t,project(t,1-fy,0),0,15);
      label(t,project(1-fx,t,0),0,15)
    }
    function dot(p,c,r){
      ctx.beginPath();ctx.arc(p[0],p[1],r,0,2*Math.PI);ctx.fillStyle=c;ctx.fill();ctx.lineWidth=2;ctx.strokeStyle="#0b1728";ctx.stroke()
    }
    for(const i of [0,32])for(const j of [0,32])dot(grid[i][j],"#e3ffff",4);
    const x=values[ax],y=values[ay],z=current(),pin=project(x,y,z);
    ctx.setLineDash([4,4]);path([project(x,y,0),pin],"#ffffffbd",1.5);ctx.setLineDash([]);
    dot(pin,"#fff",7);dot(pin,"#ff794e",4);
    label(fmt(z),pin,0,-14,"#fff",13);
  }
  function current(){
    if(generation>5)return blend(corners,values[ax],values[ay]);
    return $("mode").selectedIndex?evaluate(terms,values):run(tree,values)
  }
  function refresh(resample=true,changed=null){
    for(const v of Object.keys(values)){
      $("val"+v).textContent=values[v].toFixed(2);
      $("in"+v).value=values[v];
      $("name"+v).textContent=v+(v===ax?" · X":v===ay?" · Y":"");
    }
    if(generation>5){
      if(resample)return updateSlice(changed);
      syncCells();
      if(busy)return;
      $("value").textContent="P = "+fmt(current());
      draw();return;
    }
    $("value").textContent="P = "+fmt(current());
    const word=vars.map(v=>values[v]).join("");
    $("rows").querySelector(".chosen")?.classList.remove("chosen");
    if(/^[01]*$/.test(word))$("rows").children[(1<<vars.length)-1-parseInt(word||"0",2)].classList.add("chosen");
    if(generation>1){
      drawCone(vars,values,$("tree"),$("mode").selectedIndex===1);
      $("coneNote").textContent=$("mode").selectedIndex
        ?"Each node shows its multilinear polynomial evaluated on the original inputs. Values are rounded."
        :"Each node applies Rule 30 to the three cells above it. Values are rounded.";
    }
    if(resample)sample();draw()
  }
  function show(){
    if(generation>5){
      terms=[];
      $("scope").textContent="Lean proves the Rule 30 circuit for all generations and uniqueness of the multilinear extension. These slices use a separate floating-point JavaScript evaluator. Lean does not check the displayed numbers.";
      if(generation>12)$("scope").textContent="Lean proves the general Rule 30 circuit and uniqueness theorems. This viewer independently simulates the four bit corners in JavaScript and interpolates between them.";
      $("proof").href="https://github.com/keithadler/lean-gct/blob/main/LeanGCT/Rule30.lean";
      refresh();return;
    }
    const reduced=$("mode").selectedIndex===1;
    terms=forms[Number(reduced)];
    $("scope").textContent=(reduced?"Lean proves uniqueness and agreement on all bit inputs.":"Lean proves agreement on all bit inputs.")+
      (generation?" This circuit and its truth table were exported from Lean.":"")+" The JavaScript display and plotting code are tested separately.";
    $("proof").href="https://github.com/keithadler/lean-gct/blob/main/LeanGCT/"+(reduced?"Multilinear":"Circuit")+".lean";
    $("poly").textContent="P = "+polynomial(terms);
    $("poly").scrollTop=0;
    $("degree").textContent="Degree "+Math.max(0,...terms.map(([k])=>k.length))+" · "+terms.length.toLocaleString("en-US")+(terms.length===1?" term":" terms");
    $("explain").textContent=generation>3?
      "Computed directly from "+generations[generation-1].bits.length.toLocaleString("en-US")+" truth-table rows. Gate expansion is skipped.":
      $("mode").selectedIndex?"Powers collapse by x² = x. This is the unique multilinear polynomial with this truth table.":"Each gate becomes arithmetic. Repeated inputs can produce higher powers.";
    refresh()
  }
  function load(src){
    const deep=/^rule30\(([1-9]\d*)\)$/i.exec(src.trim());
    if(deep&&Number(deep[1])>10000){$("error").textContent="Choose generation 1–10,000.";return}
    if(deep&&Number(deep[1])<6)return load(generations[Number(deep[1])-1].source);
    if(deep){
      generation=Number(deep[1]);
      vars=generation>12?[String(-generation),String(generation)]:Array.from({length:2*generation+1},(_,j)=>j>generation?"+"+(j-generation):String(j-generation));
      tree=null;forms=null;
      $("mode").selectedIndex=1;
      $("mode").disabled=true;
    }else try{
      const t=parse(src),names=[];
      function walk(q){if(q.v){if(/[a-z]/.test(q.v)&&!names.includes(q.v))names.push(q.v)}else{walk(q.a);if(q.b)walk(q.b)}}
      const n=generationOf(t);
      walk(t);if(!n&&names.length>8)throw Error("Use at most eight different inputs.");
      forms=[n>3?null:compile(t),compile(t,true)];
      if(n>3)$("mode").selectedIndex=1;
      else if(generation>3)$("mode").selectedIndex=0;
      $("mode").disabled=n>3;
      tree=t;vars=names;
    }catch(e){$("error").textContent=e.message+" Showing the last valid plot.";return}
    $("error").textContent="";$("src").value=src;
    $("demo").value=Object.keys(examples).find(k=>examples[k]===src)||"Custom";
    stopJob();
    if(!deep)generation=generationOf(tree);
    $("tree").hidden=$("truth").hidden=!!deep;
    $("cellPanel").hidden=$("cornerPanel").hidden=!deep;
    $("verified").querySelector("summary").textContent=deep?"Lean proof and numerical method":"✓ Lean-verified translation";
    $("polyTitle").textContent=deep?"Slice polynomial":"Polynomial";
    $("cellCount").textContent=vars.length+" cells";
    $("poly").scrollTop=0;
    const rule=generation>0;
    if(rule)$("demo").value="Rule 30";
    $("large").hidden=$("gen").hidden=!rule;
    $("steps").value=generation;
    $("jump").onsubmit=e=>{e.preventDefault();load("Rule30("+Number($("steps").value)+")")};
    $("quick").querySelectorAll("button").forEach(b=>{
      b.setAttribute("aria-pressed",Number(b.textContent)===generation);
      b.onclick=()=>load("Rule30("+b.textContent+")");
    });
    $("setAxes").hidden=$("boolean").hidden=generation<=12;
    $("fractional").hidden=$("selectAxes").hidden=generation>12;
    $("axisError").textContent="";
    $("gen").querySelectorAll("button").forEach((b,i)=>{
      b.setAttribute("aria-pressed",generation===i+1);
      b.onclick=()=>load(i>=5?"Rule30("+(i+1)+")":i?generations[i].source:examples["Rule 30"]);
    });
    const dims=vars.slice();
    for(const d of ["x","y"])if(dims.length<2&&!dims.includes(d))dims.push(d);
    ax=rule?"c":dims[0];ay=generation===4?"g":rule?"r":dims[1];
    if(deep){ax=vars[0];ay=vars[vars.length-1];selected="0"}
    values=Object.fromEntries(dims.map((v,i)=>[v,v===ax?.32:v===ay?.64:0]));
    for(const id of ["ax","ay"])options($(id),dims);
    $("ax").value=ax;$("ay").value=ay;
    $("coneNote").textContent="";
    if(generation<=1)drawTree(tree,$("tree"));
    $("rows").classList.toggle("wide",vars.length>=5);
    $("rows").classList.toggle("long",vars.length>8);
    axisSliders();
    if(deep)cellControls();
    $("rows").scrollTop=0;
    $("rows").replaceChildren();$("order").textContent=vars.join(" ")+" → P";
    if(!deep)for(let i=(1<<vars.length)-1;i>=0;i--){
      const word=vars.length?i.toString(2).padStart(vars.length,"0"):"";
      const a=Object.fromEntries(vars.map((v,j)=>[v,+word[j]]));
      const b=document.createElement("button");b.dataset.word=word;
      b.innerHTML=`${word||"∅"} → <b>${run(tree,a)}</b>`;
      b.onclick=()=>{Object.assign(values,a);refresh()};
      $("rows").append(b)
    }
    if(!deep&&rule&&[...$("rows").querySelectorAll("b")].map(b=>b.textContent).join("")!==generations[generation-1].bits)
      throw Error("Rule 30 disagrees with Lean");
    $("history").hidden=!rule;
    if(rule){
      const c=$("strip").getContext("2d");
      let row=Array.from({length:97},(_,i)=>+(i===48));
      c.clearRect(0,0,97,32);c.fillStyle="#70edca";
      for(let j=0;j<32;j++){
        row.forEach((b,i)=>{if(b)c.fillRect(i,j,1,1)});
        row=row.map((b,i)=>run(ruleTrees[0],{l:row[i-1]||0,c:b,r:row[i+1]||0}))
      }
    }
    show()
  }
  root.querySelector("form").onsubmit=e=>{e.preventDefault();load($("src").value)};
  $("demo").onchange=e=>{const s=examples[e.target.value];if(s)load(s);else $("src").select()};
  $("mode").onchange=show;
  for(const id of ["ax","ay"])$(id).onchange=()=>{
    if($("ax").value===$("ay").value)$(id==="ax"?"ay":"ax").value=id==="ax"?ax:ay;
    ax=$("ax").value;ay=$("ay").value;refresh()
  };
  $("copy").onclick=async()=>{
    try{await navigator.clipboard.writeText($("poly").textContent+(generation>5?"  ("+$("degree").textContent+")":""));$("copy").textContent="Copied";setTimeout(()=>$("copy").textContent="Copy",1400)}
    catch{const r=document.createRange();r.selectNodeContents($("poly"));getSelection().removeAllRanges();getSelection().addRange(r)}
  };
  function rotate(dx,dy){angle+=dx;pitch=Math.max(.08,Math.min(1.54,pitch+dy));draw()}
  function tick(t){if(!spin)return;rotate(Math.min(50,t-prev)*.0005,0);prev=t;frame=requestAnimationFrame(tick)}
  function spinning(x){spin=x;cancelAnimationFrame(frame);$("spin").setAttribute("aria-pressed",spin);$("spin").textContent=spin?"Ⅱ Pause":"↻ Spin";if(x){prev=performance.now();frame=requestAnimationFrame(tick)}}
  $("spin").onclick=()=>spinning(!spin);
  canvas.onpointerdown=e=>{spinning(false);drag=e;canvas.setPointerCapture(e.pointerId)};
  canvas.onpointermove=e=>{if(drag){rotate((e.clientX-drag.clientX)*.01,(e.clientY-drag.clientY)*.009);drag=e}};
  canvas.onlostpointercapture=()=>drag=null;
  function magnify(v){zoom=Math.max(.48,Math.min(2.8,zoom*v));draw()}
  canvas.onwheel=e=>{e.preventDefault();magnify(Math.exp(-e.deltaY*.002))};
  canvas.onkeydown=e=>{const v={ArrowLeft:[-.1,0],ArrowRight:[.1,0],ArrowUp:[0,.1],ArrowDown:[0,-.1]}[e.key];if(v){e.preventDefault();rotate(...v)}};
  $("plus").onclick=()=>magnify(1.15);$("minus").onclick=()=>magnify(1/1.15);
  $("reset").onclick=()=>{spinning(false);angle=.39;pitch=.65;zoom=1;draw()};
  $("save").onclick=()=>{
    const c=document.createElement("canvas");c.width=canvas.width;c.height=canvas.height+(generation>5?260:180);
    const g=c.getContext("2d");g.fillStyle="#0e1826";g.fillRect(0,0,c.width,c.height);g.fillStyle="#ecf5ff";g.font="bold 26px sans-serif";
    g.fillText(generation?"Rule 30   /   Generation "+generation:$("demo").value+"   /   "+$("src").value,20,44,c.width-40);
    g.fillStyle="#70edca";g.font="italic 30px Georgia";g.fillText(terms.length>10?$("mode").value+" · "+$("degree").textContent:$("poly").textContent,20,94,c.width-40);
    g.drawImage(canvas,0,108);g.font="20px monospace";
    if(generation>5){
      g.fillText($("degree").textContent+"    P="+fmt(current()),20,c.height-112,c.width-40);
      for(let i=0;i<vars.length;i+=9)g.fillText(vars.slice(i,i+9).map(k=>k+"="+values[k]).join("  "),20,c.height-82+30*(i/9),c.width-40);
    }else g.fillText(Object.entries(values).map(([k,v])=>k+"="+v).join("  ")+"   P="+fmt(current()),20,c.height-22,c.width-40);
    const a=document.createElement("a");a.href=c.toDataURL();a.download="circuit-surface.png";a.click()
  };
  load(initial);
  const observer=new ResizeObserver(draw);observer.observe(canvas);
  return ()=>{stopJob();observer.disconnect();cancelAnimationFrame(frame);root.replaceChildren()}
}

export default function CircuitWidget({source}){
  const ref=React.useRef(null);
  React.useEffect(()=>mount(ref.current,source),[source]);
  return React.createElement("div",{ref,style:{width:"100%",minWidth:0}});
}
