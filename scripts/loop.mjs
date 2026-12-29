// Check the engine inside docs/loop.html against the repository's gate simulator, tick by tick.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read = path => readFileSync(new URL(path, import.meta.url), 'utf8');
const load = (code, names) => import('data:text/javascript,' + encodeURIComponent(`${code}\nexport {${names}}`));
const m = await load(read('../widget/Machine.js').split('// ---- view ----')[0], 'parseBench,machines,simulate,defaultStim');
const L = await load(read('../docs/loop.html').split('// ---- engine ----')[1].split('// ---- view ----')[0], 'waves,glitched,FIRST,LAG,HISTORY,PERIOD');
const c = m.parseBench(m.machines.rule30.bench), clocks = L.FIRST + L.LAG + 1, sim = m.simulate(c, m.defaultStim(c, clocks), clocks);
assert.equal(sim.period, L.PERIOD);
let samples = 0, glitches = 0;
for (const [gate, wave] of [['Q', 'Q'], ['O', 'O'], ['N', 'X']]) for (let i = 0; i < 16; i++) {
  const w = sim.waves[c.byName.get(gate + i)];
  for (let t = 0; t < clocks * L.PERIOD; t++, samples++) assert.equal(w[t], L.waves[wave][t] >> i & 1);
}
for (let i = 0; i < 16; i++) {
  const starts = new Set(sim.runs[c.byName.get('N' + i)].filter(r => r.glitch).map(r => r.a));
  for (let k = 1; k < clocks; k++) {
    assert.equal(starts.has(k * L.PERIOD + 1), L.glitched(k, i));
    if (k >= L.FIRST && k < L.FIRST + L.LAG) glitches += L.glitched(k, i);
  }
}
// Everything on screen at the start returns one cell over at the end, so the loop has no seam.
const turn = v => (v << 1 & 65535) | v >> 15;
for (let t = (L.FIRST - L.HISTORY) * L.PERIOD; t <= L.FIRST * L.PERIOD; t++)
  for (const k of 'QOX') assert.equal(L.waves[k][t + L.LAG * L.PERIOD], turn(L.waves[k][t]));
assert.equal(glitches, 1126);
console.log(`${samples} wire samples and ${glitches} glitches match. The loop closes one cell over.`);
