// Exact orbit of a single live cell. Bit i denotes register Qi.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const code = readFileSync(new URL('../widget/Machine.js',import.meta.url),'utf8').split('// ---- view ----')[0];
const {parseBench,machines,simulate,defaultStim} = await import('data:text/javascript,'+encodeURIComponent(code+'\nexport {parseBench,machines,simulate,defaultStim}'));
function study(n) {
  const mask = 2**n-1;
  const rotate = x => ((x<<1)&mask) | (x>>>(n-1));
  const step = x => rotate(x) ^ (x | (x>>>1) | ((x&1)<<(n-1)));
  const seen = new Map(), rows = [];
  let x = 1<<(n>>1);
  while (!seen.has(x)) {
    seen.set(x,rows.length);
    rows.push(x);
    x = step(x);
  }
  const start = seen.get(x), period = rows.length-start;
  let lag = period, shift = 0, y = x;
  for (let i=1;i<n;i++) {
    y = rotate(y);
    const t = seen.get(y)-start;
    if (t>0 && t<lag) { lag=t; shift=i; }
  }
  const at = t => rows[t<start?t:start+(t-start)%period];
  const matches = t => {
    let r = at(t);
    for(let i=0;i<shift;i++) r=rotate(r);
    return r===at(t+lag);
  };
  for(let t=start;t<rows.length;t++) assert(matches(t));
  if(start) assert(!matches(start-1));
  console.log([n,start,lag,shift,period].join(','));
  if(n!==16) return;
  assert.deepEqual([start,lag,shift,period],[58,376,1,6016]);
  const c = parseBench(machines.rule30.bench), count = rows.length+lag+1;
  const sim = simulate(c,defaultStim(c,count),count);
  for(let t=0;t<count;t++) for(let i=0;i<n;i++) {
    const wire = c.byName.get('Q'+i);
    assert.equal(sim.waves[wire][t*sim.period], (at(t)>>i)&1);
  }
  // At a clock edge combinational wires still reflect the previous row.
  // Check one complete cycle starting at the next edge, including glitches.
  const P = sim.period;
  let glitches = 0;
  const marks = sim.runs.map(runs => new Set(runs.filter(r=>r.glitch).map(r=>r.a)));
  for (const name of ['Q','O','N']) for(let i=0;i<n;i++){
    const a = c.byName.get(name+i), b = c.byName.get(name+((i+1)%n));
    for(let tick=(start+1)*P;tick<(start+1+period)*P;tick++){
      assert.equal(sim.waves[a][tick],sim.waves[b][tick+lag*P]);
      assert.equal(marks[a].has(tick),marks[b].has(tick+lag*P));
      if(marks[a].has(tick)) glitches++;
      if(name==='N' && tick%P===1){
        const t=Math.floor(tick/P), bit=(v,j)=>(v>>((j+n)%n))&1;
        const or=v=>bit(v,i)|bit(v,i+1);
        const prev=at(t-1), now=at(t);
        const predicted=bit(prev,i-1)!==bit(now,i-1) && or(prev)!==or(now);
        assert.equal(marks[a].has(tick),predicted);
      }
    }
  }
  assert.equal(glitches,18016);
  console.error('Matching wire samples:',period*P*3*n,'glitch starts:',glitches);
  // Reverse breadth-first search from every state in this particular cycle.
  const incoming = Array.from({length:mask+1},()=>[]);
  for(let i=0;i<=mask;i++) incoming[step(i)].push(i);
  const basin = new Set(rows.slice(start));
  for(const v of basin) for(const u of incoming[v]) basin.add(u);
  assert.equal(basin.size,32496);
  console.error('Gate simulator matched',count,'rows. Basin:',basin.size,'of',mask+1);
}
console.log('width,transient,relative_period,shift_toward_higher_indices,period');
for(let n=3;n<=24;n++) study(n);
