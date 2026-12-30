// ---- a gate circuit for any elementary rule ----
// Taken from the XOR-of-ANDs formula. a + b + ab is drawn as one OR gate.
// Inputs are masks: 4 = left, 2 = own cell, 1 = right.
function ringCircuit(R){
  const has=new Set();
  for(let m=0;m<8;m++){let v=0;for(let s=m;;s=(s-1)&m){v^=R>>s&1;if(!s)break}if(v)has.add(m)}
  const mid=[];
  for(const [a,b] of [[2,1],[4,2],[4,1]])if(has.has(a)&&has.has(b)&&has.has(a|b)){for(const m of [a,b,a|b])has.delete(m);mid.push({op:'OR',mask:a|b})}
  for(const m of [6,3,5,7])if(has.has(m))mid.push({op:'AND',mask:m});
  const single=[4,2,1].filter(m=>has.has(m)),invert=has.has(0),n=single.length+mid.length;
  return {R,mid,single,invert,last:n>1?(invert?'XNOR':'XOR'):n?(invert?'NOT':'buffer'):'constant '+(invert?1:0)};
}
const ringBit=(x,i)=>x>>(i+16)%16&1;
const ringPick=(x,i)=>ringBit(x,i-1)<<2|ringBit(x,i)<<1|ringBit(x,i+1);
const ringMid=(g,p)=>g.op==='OR'?+((p&g.mask)!==0):+((p&g.mask)===g.mask);
// One clock has four gate delays. New bits load at delay 0, the first gates answer at
// delay 1, and the last gate answers at delays 1 and 2. `prev` is the row before `now`.
function ringLast(C,prev,now,delay,i){
  const row=delay<1?prev:now,p=ringPick(row,i),q=ringPick(delay<2?prev:now,i);
  let v=+C.invert;for(const m of C.single)v^=+((p&m)!==0);for(const g of C.mid)v^=ringMid(g,q);return v;
}
const ringGlitch=(C,prev,now,i)=>{const a=ringLast(C,prev,now,0,i),b=ringLast(C,prev,now,1,i);return a!==b&&b!==ringLast(C,prev,now,2,i)};
if(typeof module!=='undefined')module.exports={ringCircuit,ringLast,ringGlitch};

// ---- WebGL view ----
function Ring3D(canvas){
  const gl=canvas.getContext('webgl2',{antialias:true,alpha:true,preserveDrawingBuffer:true});if(!gl)return null;
  const VS=`#version 300 es
layout(location=0)in vec3 p;layout(location=1)in vec3 n;layout(location=2)in vec3 c;layout(location=3)in vec3 ax;layout(location=4)in vec3 ay;layout(location=5)in vec3 az;layout(location=6)in vec4 col;
uniform mat4 M;out vec3 N;out vec3 W;out vec4 C;
void main(){vec3 w=c+ax*p.x+ay*p.y+az*p.z;W=w;N=ax*n.x/dot(ax,ax)+ay*n.y/dot(ay,ay)+az*n.z/dot(az,az);C=col;gl_Position=M*vec4(w,1.);}`;
  const FS=`#version 300 es
precision highp float;in vec3 N;in vec3 W;in vec4 C;uniform vec3 E;uniform float D;out vec4 o;
void main(){vec3 n=normalize(N),v=normalize(E-W);float d=.42+.4*max(0.,dot(n,normalize(vec3(-.35,.75,.6))))+.25*max(0.,dot(n,v));
float a=1.-smoothstep(D*.3,D,-W.z);o=vec4(C.rgb*mix(d,1.,C.a)*a,a);}`;
  const prog=gl.createProgram();
  for(const [k,s] of [[gl.VERTEX_SHADER,VS],[gl.FRAGMENT_SHADER,FS]]){const h=gl.createShader(k);gl.shaderSource(h,s);gl.compileShader(h);if(!gl.getShaderParameter(h,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(h));gl.attachShader(prog,h)}
  gl.linkProgram(prog);gl.useProgram(prog);
  const uM=gl.getUniformLocation(prog,'M'),uE=gl.getUniformLocation(prog,'E'),uD=gl.getUniformLocation(prog,'D');
  const prism=(k,turn=0)=>{const v=[],s=k===4?Math.SQRT2:1,P=i=>{const a=turn+2*Math.PI*i/k;return[s*Math.cos(a),s*Math.sin(a)]};
    for(let i=0;i<k;i++){const[a,b]=P(i),[c,d]=P(i+1),m=turn+2*Math.PI*(i+.5)/k,x=Math.cos(m),y=Math.sin(m);
      for(const q of [[a,b,-1],[c,d,-1],[c,d,1],[a,b,-1],[c,d,1],[a,b,1]])v.push(...q,x,y,0);
      for(const z of [1,-1])v.push(0,0,z,0,0,z,a,b,z,0,0,z,c,d,z,0,0,z)}
    return new Float32Array(v)};
  const mesh=data=>{const vao=gl.createVertexArray(),inst=gl.createBuffer();gl.bindVertexArray(vao);
    gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ARRAY_BUFFER,data,gl.STATIC_DRAW);
    for(const k of [0,1]){gl.enableVertexAttribArray(k);gl.vertexAttribPointer(k,3,gl.FLOAT,false,24,k*12)}
    gl.bindBuffer(gl.ARRAY_BUFFER,inst);
    for(let k=0;k<5;k++){gl.enableVertexAttribArray(2+k);gl.vertexAttribPointer(2+k,k===4?4:3,gl.FLOAT,false,64,k*12);gl.vertexAttribDivisor(2+k,1)}
    return{vao,inst,count:data.length/6,list:[]}};
  const box=mesh(prism(4,Math.PI/4)),disc=mesh(prism(20)),hex=mesh(prism(6)),all=[box,disc,hex];
  const rgb=h=>[1,3,5].map(k=>parseInt(h.slice(k,k+2),16)/255);
  const ORANGE=rgb('#ff8a2b'),OFF=rgb('#3a5876'),REG=rgb('#6f58c9'),WHITE=rgb('#eafff8'),RAIL=rgb('#2c4663'),MINT=rgb('#62efc4');
  const RQ=2,RO=1.18,RX=2.86,PERIOD=4,DZ=.115;
  const ang=i=>Math.PI/2-Math.PI*i/8,at=(r,i,z=0)=>[r*Math.cos(ang(i)),r*Math.sin(ang(i)),z];
  const put=(m,c,x,y,z,col,glow)=>m.list.push(...c,...x,...y,...z,...col,glow);
  const block=(m,r,i,z0,z1,w,h,col,glow)=>{const s=Math.sin(ang(i)),c=Math.cos(ang(i));put(m,[r*c,r*s,(z0+z1)/2],[-s*w,c*w,0],[c*h,s*h,0],[0,0,(z1-z0)/2],col,glow)};
  const wire=(a,b,on)=>{const d=b.map((v,k)=>v-a[k]),l=Math.hypot(...d);if(l<1e-6)return;const w=on?.032:.013,e=d.map(v=>v/l),h=Math.hypot(e[0],e[1]);
    const x=h>1e-4?[-e[1]/h,e[0]/h,0]:[1,0,0],y=[e[1]*x[2]-e[2]*x[1],e[2]*x[0]-e[0]*x[2],e[0]*x[1]-e[1]*x[0]];
    put(box,a.map((v,k)=>(v+b[k])/2),x.map(v=>v*w),y.map(v=>v*w),d.map(v=>v/2),on?MINT:OFF,on?.75:.35)};
  const arc=(r,i,j,z,on)=>{for(let s=0;s<5;s++)wire(at(r,i+(j-i)*s/5,z),at(r,i+(j-i)*(s+1)/5,z),on)};
  // `row(k)` gives the row at clock k, or null before the start.
  function build({C,row,f,gates,past,history,color}){
    for(const m of all)m.list=[];
    const t=Math.floor(f),clock=Math.floor(t/PERIOD),delay=t%PERIOD,now=row(clock),prev=row(clock-1)??now;
    const oldest=Math.max(0,f-history*PERIOD),back=x=>-(f-x)*DZ,trail=rgb(color);
    for(let i=0;i<16;i++){
      const q=ringBit(now,i);
      block(box,RQ,i,-.05,.3,.24,.2,q?WHITE:REG,q?.8:.25);block(box,RQ,i,-.12,-.05,.29,.25,REG,.45);
      if(gates){
        const out=ringLast(C,prev,now,delay,i),hot=delay===1&&ringGlitch(C,prev,now,i),p=ringPick(now,i),pm=ringPick(delay<1?prev:now,i);
        block(disc,RX,i,-.08,.3,.17,.17,hot?ORANGE:out?WHITE:OFF,hot?1:out?.6:.15);
        wire(at(RX,i,.1),at(RQ,i,.1),out);
        C.mid.forEach((g,k)=>{
          const a=i+({3:.5,6:-.5}[g.mask]||0),z=.36*k,on=ringMid(g,pm);
          block(g.op==='OR'?hex:box,RO,a,z-.08,z+.12,g.op==='OR'?.15:.12,g.op==='OR'?.15:.12,on?WHITE:OFF,on?.6:.15);
          for(const [m,d] of [[4,-1],[2,0],[1,1]])if(g.mask&m)wire(at(RQ,i+d,0),at(RO,a,z),!!(p&m));
          wire(at(RO,a,z+.02),at(2.42,i+.5,z+.02),on);wire(at(2.42,i+.5,z+.02),at(RX,i,.02),on)});
        for(const m of C.single){const on=!!(p&m);
          if(m===2){wire(at(RQ,i,.24),at(RX,i,.24),on);continue}
          const d=m===4?-1:1,r=m===4?3.2:3.36,a=i+d*.76;
          wire(at(RQ,i+d,.02),at(r,a,.02),on);arc(r,a,i,.02,on);wire(at(r,i,.02),at(RX,i,.02),on)}
      }
      if(!past)continue;
      block(box,RQ,i,back(oldest),-.12,.045,.03,RAIL,.5);
      if(gates)block(box,RX,i,back(oldest),-.08,.016,.016,RAIL,.5);
      for(let c=Math.floor(oldest/PERIOD);c<=clock;){
        if(!ringBit(row(c),i)){c++;continue}
        let e=c;while(e<=clock&&ringBit(row(e),i))e++;
        const z0=back(Math.max(oldest,c*PERIOD)),z1=Math.min(-.1,back(Math.min(f,e*PERIOD))-(e<=clock?.03:0));
        if(z1>z0)block(box,RQ,i,z0,z1,.24,.11,trail,.3);c=e}
      if(gates)for(let c=Math.max(1,Math.ceil(oldest/PERIOD));c<=clock;c++)if(c*PERIOD+1<=f&&ringGlitch(C,row(c-1),row(c),i))
        block(box,RX,i,back(c*PERIOD+2),Math.min(-.02,back(c*PERIOD+1)),.12,.12,ORANGE,.9);
    }
  }
  function camera(asp,{yaw=0,pitch=0,zoom=1,gates,history}){
    const a=.98+yaw,b=.33+pitch,D=(gates?19:15.5)/Math.min(1,Math.max(.42,asp*(gates?.82:1)))/zoom,T=[0,0,gates?-4:-history*PERIOD*DZ*.36];
    const e=[T[0]-D*Math.sin(a)*Math.cos(b),T[1]+D*Math.sin(b),T[2]+D*Math.cos(a)*Math.cos(b)];
    const nrm=v=>{const l=Math.hypot(...v);return v.map(x=>x/l)},X=(p,q)=>[p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]],dot=(p,q)=>p[0]*q[0]+p[1]*q[1]+p[2]*q[2];
    const z=nrm(e.map((v,k)=>v-T[k])),x=nrm(X([0,1,0],z)),y=X(z,x),F=1/Math.tan(.29),n=.5,r=90,A=(r+n)/(n-r),B=2*r*n/(n-r),V=[x,y,z].map(v=>[...v,-dot(v,e)]);
    const P=[V[0].map(v=>v*F/asp),V[1].map(v=>v*F),V[2].map((v,k)=>v*A+(k===3?B:0)),V[2].map(v=>-v)];
    return{e,M:new Float32Array([0,1,2,3].flatMap(c=>P.map(q=>q[c])))};
  }
  return function draw(o){
    const w=canvas.width,h=canvas.height;build(o);const cam=camera(w/h,o);
    gl.viewport(0,0,w,h);gl.enable(gl.DEPTH_TEST);gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
    gl.uniformMatrix4fv(uM,false,cam.M);gl.uniform3fv(uE,cam.e);gl.uniform1f(uD,o.history*PERIOD*DZ);
    for(const m of all){gl.bindVertexArray(m.vao);gl.bindBuffer(gl.ARRAY_BUFFER,m.inst);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(m.list),gl.DYNAMIC_DRAW);gl.drawArraysInstanced(gl.TRIANGLES,0,m.count,m.list.length/16)}
  };
}
