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
  @container(max-width:780px){.split{display:flex;flex-direction:column}aside{display:contents}section,article{padding:14px!important;margin:0!important}section:nth-child(n+3){order:3}header{padding:12px}#tree{max-height:124px}#map{height:340px}.tray{padding:11px}.hint{margin-top:6px}}
  </style>
  <main>
  <header><svg class="logo" viewBox="0 0 32 32" fill="none" stroke="#70edca" stroke-width="1.7"><path d="M2 9 16 2l14 7-14 7zM2 16l14 7 14-7M2 23l14 7 14-7"/></svg>
  <h1>Circuit → Polynomial</h1><select id="demo" aria-label="Examples"></select></header>
  <div class="split"><aside>
  <section><div class="bar"><label for="src">Boolean circuit</label></div>
  <form class="row"><input type="text" id="src" spellcheck="false" autocomplete="off"><button class="primary">Plot</button></form>
  <div role="alert" id="error"></div>
  <details><summary>Input syntax</summary>Use single letters, 0, 1, parentheses and NOT (!), AND (&amp;), XOR (^), OR (|), in that precedence order. Up to 8 inputs.</details>
  <div id="gen" class="row"><span class="label">Generation</span><span class="spacer"></span><button>1</button><button>2</button><button>3</button><button>4</button><button>5</button></div>
  <div id="tree"></div><div id="coneNote" class="sub"></div></section>
  <section><div class="bar"><span class="label">Polynomial</span><button id="copy">Copy</button></div>
  <div id="poly"></div><div class="row"><select id="mode" aria-label="Polynomial form"><option>Gate expansion</option><option>Multilinear</option></select><span class="sub" id="degree"></span></div>
  <details id="verified" class="sub"><summary>✓ Lean-verified translation</summary>
  <p id="scope"></p><a id="proof" target="_blank" rel="noopener">Read the proof ↗</a></details>
  <div class="sub" id="explain" style="margin-top:9px"></div></section>
  <section><div class="bar"><span class="label">Truth table</span><span class="mono" id="order"></span></div>
  <div id="rows"></div><div class="sub" style="margin-top:9px">Select a row to inspect its point.</div></section>
  <section id="history"><div class="bar"><span class="label">Rule 30</span><span class="sub">32 generations</span></div><canvas id="strip" width="97" height="32"></canvas></section>
  </aside>
  <article><div class="bar"><span class="label">3D surface</span><div class="tools">
  <button id="spin" aria-pressed="false">↻ Spin</button><button id="minus" aria-label="Zoom out">−</button><button id="plus" aria-label="Zoom in">+</button><button id="reset">Reset view</button><button id="save">PNG ↓</button></div></div>
  <canvas id="map" tabindex="0" aria-label="Polynomial surface. Drag or use arrow keys to rotate."></canvas>
  <div class="row hint"><span class="sub">Drag to rotate · Scroll to zoom</span><div class="legend">0<i></i>1</div></div>
  <div class="tray"><div class="row"><label for="ax">X</label><select id="ax"></select><label for="ay">Y</label><select id="ay"></select><span class="spacer"></span><output id="value"></output></div>
  <div id="vars"></div></div></article></div></main>`;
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
  function sample(){
    const n=32;
    const at=$("mode").selectedIndex?slice(terms,values,ax,ay):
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
    return $("mode").selectedIndex?evaluate(terms,values):run(tree,values)
  }
  function refresh(resample=true){
    for(const v of Object.keys(values)){
      $("val"+v).textContent=values[v].toFixed(2);
      $("in"+v).value=values[v];
      $("name"+v).textContent=v+(v===ax?" · X":v===ay?" · Y":"");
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
    try{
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
    generation=generationOf(tree);
    const rule=generation>0;
    if(rule)$("demo").value="Rule 30";
    $("gen").hidden=!rule;
    $("gen").querySelectorAll("button").forEach((b,i)=>{
      b.setAttribute("aria-pressed",generation===i+1);
      b.onclick=()=>load(i?generations[i].source:examples["Rule 30"]);
    });
    const dims=vars.slice();
    for(const d of ["x","y"])if(dims.length<2&&!dims.includes(d))dims.push(d);
    ax=rule?"c":dims[0];ay=generation===4?"g":rule?"r":dims[1];
    values=Object.fromEntries(dims.map((v,i)=>[v,v===ax?.32:v===ay?.64:0]));
    for(const id of ["ax","ay"])options($(id),dims);
    $("ax").value=ax;$("ay").value=ay;
    $("coneNote").textContent="";
    if(generation<=1)drawTree(tree,$("tree"));
    $("rows").classList.toggle("wide",vars.length>=5);
    $("rows").classList.toggle("long",vars.length>8);
    $("vars").innerHTML=dims.map(v=>`<div class="slider"><span id="name${v}"></span><input aria-label="${v}" id="in${v}" type="range" min="0" max="1" step=".01"><output id="val${v}"></output></div>`).join("");
    for(const v of dims)$("in"+v).oninput=e=>{values[v]=+e.target.value;refresh(v!==ax&&v!==ay)};
    $("rows").scrollTop=0;
    $("rows").replaceChildren();$("order").textContent=vars.join(" ")+" → P";
    for(let i=(1<<vars.length)-1;i>=0;i--){
      const word=vars.length?i.toString(2).padStart(vars.length,"0"):"";
      const a=Object.fromEntries(vars.map((v,j)=>[v,+word[j]]));
      const b=document.createElement("button");b.dataset.word=word;
      b.innerHTML=`${word||"∅"} → <b>${run(tree,a)}</b>`;
      b.onclick=()=>{Object.assign(values,a);refresh()};
      $("rows").append(b)
    }
    if(rule&&[...$("rows").querySelectorAll("b")].map(b=>b.textContent).join("")!==generations[generation-1].bits)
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
    try{await navigator.clipboard.writeText($("poly").textContent);$("copy").textContent="Copied";setTimeout(()=>$("copy").textContent="Copy",1400)}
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
    const c=document.createElement("canvas");c.width=canvas.width;c.height=canvas.height+180;
    const g=c.getContext("2d");g.fillStyle="#0e1826";g.fillRect(0,0,c.width,c.height);g.fillStyle="#ecf5ff";g.font="bold 26px sans-serif";
    g.fillText(generation?"Rule 30   /   Generation "+generation:$("demo").value+"   /   "+$("src").value,20,44,c.width-40);
    g.fillStyle="#70edca";g.font="italic 30px Georgia";g.fillText(terms.length>10?$("mode").value+" · "+$("degree").textContent:$("poly").textContent,20,94,c.width-40);
    g.drawImage(canvas,0,108);g.font="20px monospace";g.fillText(Object.entries(values).map(([k,v])=>k+"="+v).join("  ")+"   P="+fmt(current()),20,c.height-22,c.width-40);
    const a=document.createElement("a");a.href=c.toDataURL();a.download="circuit-surface.png";a.click()
  };
  load(initial);
  const observer=new ResizeObserver(draw);observer.observe(canvas);
  return ()=>{observer.disconnect();cancelAnimationFrame(frame);root.replaceChildren()}
}

export default function CircuitWidget({source}){
  const ref=React.useRef(null);
  React.useEffect(()=>mount(ref.current,source),[source]);
  return React.createElement("div",{ref,style:{width:"100%",minWidth:0}});
}
