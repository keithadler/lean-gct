// Exhaustive glitch and settling-time counts under the unit-delay model.
// Every ordered pair of input settings: settle on the first, switch to the second.
import {readFileSync, writeFileSync} from 'node:fs';
const code = readFileSync(new URL('../../widget/Machine.js', import.meta.url), 'utf8').split('// ---- view ----')[0];
const {machines, parseBench, rankNets} = await import('data:text/javascript,' +
  encodeURIComponent(code + '\nexport {machines,parseBench,rankNets}'));
const OP = {AND: (a, b) => a & b, NAND: (a, b) => a & b, OR: (a, b) => a | b, NOR: (a, b) => a | b, XOR: (a, b) => a ^ b, XNOR: (a, b) => a ^ b};
const flip = new Set(["NAND", "NOR", "XNOR", "NOT"]);
const report = {};

// Bit-parallel: each 32-bit word carries 32 independent transitions.
for (const name of ["c17", "adder", "multiplier"]) {
  const c = parseBench(machines[name].bench), {rank, depth} = rankNets(c), n = c.nets.length;
  const ins = c.nets.flatMap((x, i) => x.kind === "INPUT" ? [i] : []), outs = new Set(c.outputs);
  const total = 4 ** ins.length, settle = Array(depth + 1).fill(0);
  let changes = 0, needed = 0, glitchy = 0;
  const eval1 = (i, v) => {
    const {kind, from} = c.nets[i]; let x = v[from[0]];
    for (let k = 1; k < from.length; k++) x = OP[kind](x, v[from[k]]);
    return flip.has(kind) ? ~x : x;
  };
  const gates = c.nets.flatMap((x, i) => x.kind === "INPUT" ? [] : [i]);
  const pop = x => { let k = 0; for (x >>>= 0; x; x &= x - 1) k++; return k; };
  for (let base = 0; base < total; base += 32) {
    const words = shift => ins.map((_, j) => { let w = 0; for (let b = 0; b < 32; b++) w |= ((base + b) >>> (shift + j) & 1) << b; return w; });
    let now = new Int32Array(n); const before = words(ins.length), after = words(0);
    ins.forEach((i, j) => now[i] = before[j]);
    [...gates].sort((a, b) => rank[a] - rank[b]).forEach(i => now[i] = eval1(i, now));
    const start = now.slice(), last = Array(32).fill(0); let any = 0;
    const toggles = new Int32Array(n);
    ins.forEach((i, j) => now[i] = after[j]);
    for (let t = 1; t <= depth; t++) {
      const next = now.slice(); let moved = 0;
      for (const i of gates) {
        next[i] = eval1(i, now); const d = next[i] ^ now[i];
        changes += pop(d); any |= toggles[i] & d; toggles[i] |= d;
        if (outs.has(i)) moved |= d;
      }
      for (let b = 0; b < 32; b++) if (moved >>> b & 1) last[b] = t;
      now = next;
    }
    for (const i of gates) needed += pop(now[i] ^ start[i]);
    glitchy += pop(any); for (const t of last) settle[t]++;
  }
  const mean = settle.reduce((s, k, t) => s + k * t, 0) / total;
  report[name] = {transitions: total, depth, worstSettle: settle.findLastIndex(Boolean), meanSettle: mean,
    settleCounts: settle, gateSwitches: changes, neededSwitches: needed, wastedFraction: 1 - needed / changes, withGlitch: glitchy / total};
}

// Rule 30: XOR output of cell i sees its left register after one delay and the
// OR after two. Enumerate the five registers that determine the next cycle.
let both = 0, left = 0, or = 0;
for (let m = 0; m < 32; m++) {
  const q = Array.from({length: 5}, (_, k) => m >> k & 1), f = k => q[k - 1] ^ (q[k] | q[k + 1]);
  const a = f(1) !== q[1], b = (f(2) | f(3)) !== (q[2] | q[3]);
  left += a; or += b; both += a && b;
}
report.rule30 = {rows: 32, leftChanges: left, orChanges: or, glitches: both};
writeFileSync(new URL('results.json', import.meta.url), JSON.stringify(report, null, 1) + "\n");
console.log(JSON.stringify(report, null, 1));
