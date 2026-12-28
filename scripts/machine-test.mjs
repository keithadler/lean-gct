// Check the gate-delay simulator against independent arithmetic and evaluation.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const code = readFileSync(new URL('../widget/Machine.js', import.meta.url), 'utf8').split('// ---- view ----')[0];
const {machines, parseBench, simulate, defaultStim, layout, rankNets} = await import('data:text/javascript,' +
  encodeURIComponent(code + '\nexport {machines,parseBench,simulate,defaultStim,layout,rankNets}'));
const load = k => parseBench(machines[k].bench);
const at = (c, s, t) => name => s.waves[c.byName.get(name)][t];
const num = (v, p, n) => Array.from({length: n}, (_, i) => v(p + i) << i).reduce((a, b) => a + b, 0);
const end = (s, k) => (k + 1) * s.period - 1;

// All 256 operand pairs, from each previous pair in sequence.
for (const [key, out] of [["adder", (v) => num(v, "S", 4) + 16 * v("C4")], ["multiplier", v => num(v, "M", 8)]]) {
  const c = load(key), pairs = Array.from({length: 256}, (_, k) => k * 91 % 256);
  const stim = c.nets.map(n => n.kind === "INPUT" ?
    pairs.map(p => (n.name[0] === "A" ? p & 15 : p >> 4) >> Number(n.name[1]) & 1) : null);
  const s = simulate(c, stim, 256);
  assert.equal(new Set(pairs).size, 256);
  pairs.forEach((p, k) => assert.equal(out(at(c, s, end(s, k))), key === "adder" ? (p & 15) + (p >> 4) : (p & 15) * (p >> 4)));
}
// Zero-delay recursive evaluation must agree with every settled net.
for (const key of Object.keys(machines)) {
  const c = load(key), s = simulate(c, defaultStim(c, 64), 64), stim = defaultStim(c, 64);
  if (s.cyclic) continue;
  let state = Object.fromEntries(c.nets.map((n, i) => [i, Number(c.init[n.name] || 0)]));
  for (let k = 0; k < 64; k++) {
    const memo = new Map();
    const ev = i => {
      if (memo.has(i)) return memo.get(i);
      const n = c.nets[i], x = n.kind === "INPUT" || n.kind === "DFF" ? [] : n.from.map(ev);
      const sum = x.reduce((a, b) => a + b, 0), all = sum === x.length;
      const v = {INPUT: () => stim[i][k], DFF: () => state[i], AND: () => all, NAND: () => !all, OR: () => sum > 0,
        NOR: () => !sum, XOR: () => sum & 1, XNOR: () => !(sum & 1), NOT: () => !x[0], BUFF: () => x[0]}[n.kind]();
      memo.set(i, Number(v)); return Number(v);
    };
    c.nets.forEach((_, i) => assert.equal(s.waves[i][end(s, k)], ev(i), `${key} ${c.nets[i].name} cycle ${k}`));
    state = Object.fromEntries(c.nets.map((n, i) => [i, n.kind === "DFF" ? ev(n.from[0]) : 0]));
  }
}
{ const c = load("counter"), stim = defaultStim(c, 40).map(x => x && x.map(() => 1)), s = simulate(c, stim, 40);
  for (let k = 0; k < 40; k++) assert.equal(num(at(c, s, end(s, k)), "Q", 4), k % 16); }
{ const c = load("lfsr"), s = simulate(c, defaultStim(c, 31), 31), q = k => num(at(c, s, end(s, k)), "Q", 4);
  assert.equal(new Set(Array.from({length: 15}, (_, k) => q(k))).size, 15); assert.equal(q(15), q(0)); }
{ const c = load("rule30"), s = simulate(c, defaultStim(c, 50), 50);
  let row = Array.from({length: 16}, (_, i) => Number(i === 8));
  for (let k = 0; k < 50; k++) {
    assert.deepEqual(row.map((_, i) => at(c, s, end(s, k))("Q" + i)), row);
    row = row.map((v, i) => row[(i + 15) % 16] ^ (v | row[(i + 1) % 16]));
  } }
{ const c = load("flipflop"), stim = defaultStim(c, 16), s = simulate(c, stim, 16);
  const clk = stim[c.byName.get("CLK")], d = stim[c.byName.get("D")]; let q = 0, changed = 0;
  assert.ok(s.settled);
  for (let k = 0; k < 16; k++) {
    if (k && clk[k] && !clk[k - 1]) { changed += q !== d[k - 1]; q = d[k - 1]; }
    const v = at(c, s, end(s, k)); assert.equal(v("Q"), q, `flip-flop ${k}`); assert.equal(v("QN"), 1 - q);
  }
  assert.ok(changed >= 3); }
{ const c = load("ring"), s = simulate(c, defaultStim(c, 16), 16), w = s.waves[c.byName.get("R4")];
  for (let t = 20; t < 70; t++) { assert.equal(w[t], w[t + 10]); assert.notEqual(w[t], w[t + 5]); }
  assert.equal(new Set(w.slice(9 * 12, 11 * 12)).size, 1); }
// Runs partition time, and every drawn wire ends at finite coordinates.
for (const key of Object.keys(machines)) {
  const c = load(key), s = simulate(c, defaultStim(c, 16), 16), l = layout(c, s);
  s.runs.forEach((r, i) => { assert.equal(r[0].a, 0); assert.equal(r.at(-1).b, s.T);
    r.forEach((q, k) => { if (k) assert.equal(q.a, r[k - 1].b); for (let t = q.a; t < q.b; t++) assert.equal(s.waves[i][t], q.v); }); });
  assert.ok(l.wires.every(w => [w.x0, w.y0, w.x1, w.y1].every(Number.isFinite)));
  assert.ok(l.wires.every(w => w.x0 === w.x1 || w.y0 === w.y1));
  assert.equal(l.nodes.length, c.nets.length + c.outputs.length);
  for (const col of new Set(l.nodes.map(n => n.r))) {
    const ys = l.nodes.filter(n => n.r === col).map(n => n.y).sort((a, b) => a - b);
    if (!l.board) ys.forEach((y, k) => k && assert.ok(y - ys[k - 1] > .7, `${key} overlap in column ${col}`));
  }
  console.log(`${key}: ${c.nets.length} nets, depth ${s.depth}, period ${s.period}, glitches ${s.glitches}`);
}
for (const [src, msg] of [["a = FOO(b)", /unknown gate/], ["a = AND(b, c)", /never defined/], ["INPUT(a)\nINPUT(a)", /twice/],
  ["a = constructor(a)", /unknown gate/], ["OUTPUT(z)", /Add at least/], ["", /Add at least/], ["INPUT(a)\nb = NOT(a, a)", /one input/], ["hello", /expected/]])
  assert.throws(() => parseBench(src), msg);
console.log("Adder, multiplier, zero-delay, counter, LFSR, Rule 30, flip-flop and oscillator checks passed.");
// Every input: 65,536 products, and 65,536 bit patterns through the sorter.
// By the zero-one principle, the second makes it sort any 16 values.
function settledAll(c, ins, check) {
  const {rank} = rankNets(c), order = c.nets.map((_, i) => i).sort((a, b) => rank[a] - rank[b]);
  for (let base = 0; base < 65536; base += 32) {
    const v = new Int32Array(c.nets.length);
    ins.forEach((name, j) => { let w = 0; for (let b = 0; b < 32; b++) w |= ((base + b) >>> j & 1) << b; v[c.byName.get(name)] = w; });
    for (const i of order) { const {kind, from} = c.nets[i]; if (kind === "INPUT") continue;
      const x = from.map(j => v[j]);
      v[i] = {AND: () => x.reduce((a, b) => a & b), OR: () => x.reduce((a, b) => a | b), XOR: () => x.reduce((a, b) => a ^ b), BUFF: () => x[0]}[kind](); }
    for (let b = 0; b < 32; b++) check(base + b, name => v[c.byName.get(name)] >>> b & 1);
  }
}
settledAll(load("multiplier8"), [..."01234567"].map(i => "A" + i).concat([..."01234567"].map(i => "B" + i)),
  (m, v) => assert.equal(num(v, "M", 16), (m & 255) * (m >> 8)));
settledAll(load("sorter"), Array.from({length: 16}, (_, i) => "I" + i), (m, v) => {
  const ones = m.toString(2).replaceAll("0", "").length; assert.equal(num(v, "Z", 16), 2 ** ones - 1); });
{ const c = load("tree"), s = simulate(c, defaultStim(c, 500), 500), c2 = {...c, stim: {}}, r = simulate(c2, defaultStim(c2, 3000), 3000);
  for (const [w, n] of [[s, 500], [r, 3000]]) for (let k = 0; k < n; k++) { const v = at(c, w, end(w, k)); assert.equal(num(v, "S", 17), num(v, "A", 16) + num(v, "B", 16)); } }
{ const c = load("rule90"), s = simulate(c, defaultStim(c, 40), 40); let row = Array.from({length: 32}, (_, i) => Number(i === 16));
  for (let k = 0; k < 40; k++) { assert.deepEqual(row.map((_, i) => at(c, s, end(s, k))("Q" + i)), row); row = row.map((_, i) => row[(i + 31) % 32] ^ row[(i + 1) % 32]); } }
// Life against a plain neighbour count, from the glider and from random boards.
for (let trial = 0; trial < 12; trial++) {
  const c = load("life"), n = 8, mod = v => (v + n) % n;
  if (trial) c.init = Object.fromEntries(c.nets.filter(x => x.kind === "DFF").map((x, i) => [x.name, Math.imul(i + 1, 0x9E3779B1 * trial) >>> 9 & 1]));
  const s = simulate(c, defaultStim(c, 33), 33);
  let b = Array.from({length: n}, (_, y) => Array.from({length: n}, (_, x) => Number(c.init[`Q_${x}_${y}`] || 0))); const first = JSON.stringify(b);
  for (let k = 0; k < 33; k++) {
    b.forEach((r, y) => r.forEach((z, x) => assert.equal(at(c, s, end(s, k))(`Q_${x}_${y}`), z)));
    if (!trial && k === 32) assert.equal(JSON.stringify(b), first);
    b = b.map((r, y) => r.map((z, x) => { let q = 0; for (const i of [-1, 0, 1]) for (const j of [-1, 0, 1]) if (i || j) q += b[mod(y + i)][mod(x + j)]; return Number(q === 3 || z && q === 2); }));
  }
}
console.log("Multiplier 8 × 8, sorter, tree adder, Rule 90 and Life checks passed.");
// Random netlists: wide and one-input gates, repeated inputs, self-loops, larger
// loops, registers feeding registers, random start values, any definition order.
let seed = 30;
const rnd = n => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return Math.floor(seed / 2 ** 32 * n); };
const kinds = ["AND", "NAND", "OR", "NOR", "XOR", "XNOR"], COUNT = 600;
const cases = [], covered = new Set(), tally = {loops: 0, registers: 0, unsettled: 0, glitches: 0};
for (let k = 0; k < COUNT; k++) {
  const ni = rnd(6), nr = rnd(6), ng = 1 + rnd(k % 10 === 0 ? 120 : 24), loop = k % 3 === 0;
  const pre = [...Array.from({length: ni}, (_, i) => "i" + i), ...Array.from({length: nr}, (_, i) => "r" + i)];
  const all = [...pre, ...Array.from({length: ng}, (_, i) => "g" + i)], any = () => all[rnd(all.length)];
  const text = [], cycles = 8;
  for (let i = 0; i < ni; i++) text.push(`INPUT(i${i})`);
  for (let i = 0; i < nr; i++) text.push(`r${i} = DFF(${any()})`);
  for (let i = 0; i < ng; i++) {
    const from = loop || !(pre.length + i) ? all : all.slice(0, pre.length + i), one = rnd(4) === 0;
    const n = one ? 1 : 1 + rnd(4), kind = one ? ["NOT", "BUFF"][rnd(2)] : kinds[rnd(6)];
    text.push(`g${i} = ${kind}(${Array.from({length: n}, () => from[rnd(from.length)]).join(", ")})`);
  }
  for (let i = text.length - 1; i > 0; i--) { const j = rnd(i + 1); [text[i], text[j]] = [text[j], text[i]]; }
  text.push("# init " + all.slice(ni).map(x => `${x}=${rnd(2)}`).join(" "), `OUTPUT(${any()})`);
  if (ni) text.push("# stim " + pre.slice(0, ni).map(x => `${x}=${Array.from({length: cycles}, () => rnd(2)).join("")}`).join(" "));
  const c = parseBench(text.join("\n")), s = simulate(c, defaultStim(c, cycles), cycles);
  assert.equal(c.nets.length, all.length);
  assert.ok(layout(c, s).wires.every(w => [w.x0, w.y0, w.x1, w.y1].every(Number.isFinite)));
  tally.loops += s.cyclic; tally.registers += nr > 0; tally.unsettled += !s.settled; tally.glitches += s.glitches > 0;
  c.nets.forEach(n => { if (n.from.length && n.kind !== "DFF") for (let t = 0; t < s.T - 1; t++)
    covered.add(n.kind + n.from.map(j => s.waves[j][t]).join("")); });
  cases.push(["random " + k, c, s]);
}
// A tick depends only on each gate's kind and input bits, so cover them all.
const every = kinds.flatMap(k => [1, 2, 3, 4].flatMap(n => Array.from({length: 2 ** n}, (_, m) => k + m.toString(2).padStart(n, "0"))));
for (const x of [...every, "NOT0", "NOT1", "BUFF0", "BUFF1"]) assert.ok(covered.has(x), "Uncovered gate case " + x);
assert.ok(Object.values(tally).every(x => x > 20), JSON.stringify(tally));
console.log(`${COUNT} random circuits, all ${every.length + 4} gate cases up to four inputs: ${JSON.stringify(tally)}`);
// Hand every trace to Lean: node scripts/machine-test.mjs cases.json
if (process.argv[2]) {
  const {writeFileSync} = await import('node:fs');
  const builtin = Object.keys(machines).map(name => { const c = load(name); return [name, c, simulate(c, defaultStim(c, 16), 16)]; });
  writeFileSync(process.argv[2], JSON.stringify([...builtin, ...cases].map(([name, c, s]) =>
    ({name, kinds: c.nets.map(n => n.kind), inputs: c.nets.map(n => n.from), rank: s.rank, cyclic: s.cyclic,
      period: s.period, waves: s.waves.map(w => w.join(""))}))));
}
