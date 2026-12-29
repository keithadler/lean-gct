// Gate-level netlists simulated with one unit of delay per gate, then drawn
// as a schematic whose past trails away behind it. No dependencies.

const KINDS = {
  AND: v => v.every(Boolean), NAND: v => !v.every(Boolean),
  OR: v => v.some(Boolean), NOR: v => !v.some(Boolean),
  XOR: v => v.filter(Boolean).length % 2 === 1, XNOR: v => v.filter(Boolean).length % 2 === 0,
  NOT: v => !v[0], BUFF: v => !!v[0]
};
const LIMIT = 2000;

// ISCAS .bench format. "# init A=1 B=1" sets start-up values and
// "# stim A=0110" sets the input bits for each cycle (repeated as needed).
// "# view rows=16 gap=1.2 grid=8 tape=1 cycles=32" chooses how to draw it.
function parseBench(src) {
  const nets = [], byName = new Map(), outputs = [], init = {}, stim = {}, view = {};
  function define(net, line) {
    if (byName.has(net.name)) throw Error(`Line ${line}: “${net.name}” is defined twice.`);
    byName.set(net.name, nets.length);
    nets.push(net);
    if (nets.length > LIMIT) throw Error(`Limit the circuit to ${LIMIT} nets.`);
  }
  src.split(/\r?\n/).forEach((raw, i) => {
    const hint = raw.match(/^\s*#\s*view\s+(.*)$/i);
    if (hint) {
      for (const [, k, v] of hint[1].matchAll(/(rows|gap|grid|tape|cycles)=(\d+(?:\.\d+)?)/g)) view[k] = Number(v);
      return;
    }
    const line = i + 1, note = raw.match(/^\s*#\s*(init|stim)\s+(.*)$/i);
    if (note) {
      for (const [, k, v] of note[2].matchAll(/([^\s=]+)=([01]+)/g))
        (note[1].toLowerCase() === "init" ? init : stim)[k] = v;
      return;
    }
    const s = raw.replace(/#.*/, "").trim();
    if (!s) return;
    let m = s.match(/^(INPUT|OUTPUT)\s*\(\s*([^\s(),]+)\s*\)$/i);
    if (m) {
      if (m[1].toUpperCase() === "INPUT") define({name: m[2], kind: "INPUT", from: []}, line);
      else outputs.push([m[2], line]);
      return;
    }
    m = s.match(/^([^\s(),=]+)\s*=\s*([A-Za-z]+)\s*\(([^()]*)\)$/);
    if (!m) throw Error(`Line ${line}: expected INPUT(a), OUTPUT(a) or a = NAND(b, c).`);
    let kind = m[2].toUpperCase();
    if (kind === "BUF") kind = "BUFF";
    if (kind === "INV") kind = "NOT";
    if (kind !== "DFF" && !Object.hasOwn(KINDS, kind)) throw Error(`Line ${line}: unknown gate “${m[2]}”.`);
    const from = m[3].split(",").map(x => x.trim());
    if (from.some(x => !x)) throw Error(`Line ${line}: missing input name.`);
    if (["DFF", "NOT", "BUFF"].includes(kind) && from.length !== 1)
      throw Error(`Line ${line}: ${kind} takes one input.`);
    define({name: m[1], kind, from, line}, line);
  });
  if (!nets.length) throw Error("Add at least one input or gate.");
  const find = (name, line) => {
    if (!byName.has(name)) throw Error(`Line ${line}: “${name}” is never defined.`);
    return byName.get(name);
  };
  for (const n of nets) n.from = n.from.map(x => find(x, n.line));
  return {nets, outputs: outputs.map(([n, l]) => find(n, l)), init, stim, view, byName};
}

const cyclesOf = c => Math.max(2, Math.min(64, Math.floor(c.view.cycles || 16)));

// Rank = longest path in gate delays from an input or register. A gate that
// closes a combinational loop is recorded in `loops` and left out of ranking.
function rankNets(c) {
  const rank = Array(c.nets.length).fill(-1), open = new Set(), loops = new Set();
  function visit(i) {
    if (rank[i] >= 0) return rank[i];
    const n = c.nets[i];
    if (n.kind === "INPUT" || n.kind === "DFF") return rank[i] = 0;
    open.add(i);
    let r = 0;
    for (const j of n.from) {
      if (open.has(j)) loops.add(j + ">" + i);
      else r = Math.max(r, visit(j));
    }
    open.delete(i);
    return rank[i] = r + 1;
  }
  c.nets.forEach((_, i) => visit(i));
  return {rank, loops, depth: Math.max(...rank)};
}

function defaultStim(c, cycles) {
  let k = 0;
  return c.nets.map(n => {
    if (n.kind !== "INPUT") return null;
    const given = c.stim[n.name], step = k++;
    return Array.from({length: cycles}, (_, t) =>
      given ? Number(given[t % given.length]) : (Math.imul(t + 1, 0x9E3779B1 ^ (step * 0x5bd1e995)) >>> 13) & 1);
  });
}

// waves[i][t] is net i after t gate delays. Inputs change and registers load
// on multiples of `period`. An acyclic circuit has settled by then because
// period > depth; see LeanGCT/Timing.lean.
function simulate(c, stim, cycles) {
  const {rank, loops, depth} = c.ranks || (c.ranks = rankNets(c));
  const cyclic = loops.size > 0, period = cyclic ? 12 : Math.max(4, depth + 2), T = cycles * period;
  const n = c.nets.length, waves = c.nets.map(() => new Uint8Array(T));
  let now = Uint8Array.from(c.nets, (net, i) =>
    net.kind === "INPUT" ? stim[i][0] : Number(c.init[net.name] || 0));
  const gate = (net, v) => Number(KINDS[net.kind](net.from.map(j => v[j])));
  const step = v => Uint8Array.from(c.nets, (net, i) => net.kind === "INPUT" || net.kind === "DFF" ? v[i] : gate(net, v));
  // Start from a settled first cycle. A loop that never settles just starts.
  let settled = false;
  for (let k = 0; k < 2 * n + 2 && !settled; k++) {
    const next = step(now);
    settled = next.every((x, i) => x === now[i]);
    now = next;
  }
  for (let t = 0; t < T; t++) {
    if (t) {
      const next = step(now);
      if (t % period === 0) c.nets.forEach((net, i) => {
        if (net.kind === "INPUT") next[i] = stim[i][t / period];
        if (net.kind === "DFF") next[i] = now[net.from[0]];
      });
      now = next;
    }
    for (let i = 0; i < n; i++) waves[i][t] = now[i];
  }
  // Merge equal ticks. A run that starts and ends inside one cycle is a
  // glitch: the net took a value that the cycle did not keep.
  const runs = waves.map(w => {
    const out = [];
    for (let a = 0, t = 1; t <= T; t++) if (t === T || w[t] !== w[a]) {
      const inside = a > 0 && t < T && Math.floor(a / period) === Math.floor(t / period);
      out.push({a, b: t, v: w[a], glitch: !cyclic && inside});
      a = t;
    }
    return out;
  });
  const glitches = cyclic ? null : runs.reduce((s, r) => s + r.filter(x => x.glitch).length, 0);
  return {waves, runs, period, cycles, T, depth, cyclic, settled, glitches, rank, loops};
}

const bits = (n, f) => Array.from({length: n}, (_, i) => f(i));
const lines = (...x) => x.flat(9).join("\n");
const stimOf = (name, values, bit) => `${name}=${values.map(v => v >> bit & 1).join("")}`;
const A4 = [5, 15, 9, 3, 15, 8, 7, 12, 0, 6, 11, 1, 14, 10, 13, 2];
const B4 = [3, 1, 6, 12, 15, 8, 9, 5, 0, 7, 4, 15, 2, 10, 11, 13];

function adder(n) {
  return lines("# stim " + bits(n, i => [stimOf("A" + i, A4, i), stimOf("B" + i, B4, i)]).flat().join(" "),
    bits(n, i => [`INPUT(A${i})`, `INPUT(B${i})`]),
    bits(n, i => i ? [`P${i} = XOR(A${i}, B${i})`, `S${i} = XOR(P${i}, C${i})`, `G${i} = NAND(A${i}, B${i})`,
      `H${i} = NAND(P${i}, C${i})`, `C${i + 1} = NAND(G${i}, H${i})`]
      : ["S0 = XOR(A0, B0)", "C1 = AND(A0, B0)"]),
    bits(n, i => `OUTPUT(S${i})`), `OUTPUT(C${n})`);
}
function multiplier(n, A = A4, B = B4) {
  const out = [];
  let row = bits(n, i => `X0_${i}`), top = null;
  bits(n, j => bits(n, i => out.push(`X${j}_${i} = AND(A${i}, B${j})`)));
  out.push("M0 = BUFF(X0_0)");
  for (let j = 1; j < n; j++) {
    const a = [...row.slice(1), top], next = [];
    let c = null;
    for (let i = 0; i < n; i++) {
      const id = `${j}_${i}`, x = `X${id}`, ins = [a[i], x, c].filter(Boolean);
      if (ins.length === 2) out.push(`S${id} = XOR(${ins})`, `C${id} = AND(${ins})`);
      else out.push(`P${id} = XOR(${ins[0]}, ${ins[1]})`, `S${id} = XOR(P${id}, ${ins[2]})`,
        `G${id} = AND(${ins[0]}, ${ins[1]})`, `H${id} = AND(P${id}, ${ins[2]})`, `C${id} = OR(G${id}, H${id})`);
      next.push(`S${id}`);
      c = `C${id}`;
    }
    row = next; top = c;
    if (j < n - 1) out.push(`M${j} = BUFF(${row[0]})`);
  }
  [...row, top].forEach((s, i) => out.push(`M${n - 1 + i} = BUFF(${s})`));
  return lines("# stim " + bits(n, i => [stimOf("A" + i, A, i), stimOf("B" + i, B, i)]).flat().join(" "),
    bits(n, i => `INPUT(A${i})`), bits(n, i => `INPUT(B${i})`), out, bits(2 * n, i => `OUTPUT(M${i})`));
}
function ruleRing(n) {
  return lines(`# init Q${n >> 1}=1`, `# view rows=${n}`,
    bits(n, i => [`Q${i} = DFF(N${i})`, `O${i} = OR(Q${i}, Q${(i + 1) % n})`, `N${i} = XOR(Q${(i + n - 1) % n}, O${i})`]),
    bits(n, i => `OUTPUT(Q${i})`));
}
// Rule 90: each cell becomes the XOR of its two neighbours.
function sierpinski(n) {
  return lines(`# init Q${n >> 1}=1`, `# view rows=${n} tape=1`,
    bits(n, i => [`Q${i} = DFF(N${i})`, `N${i} = XOR(Q${(i + n - 1) % n}, Q${(i + 1) % n})`]));
}
// Batcher's odd-even merge sort. On bits, a comparator is one OR and one AND.
function sorter(n) {
  const out = [], now = bits(n, i => `I${i}`);
  let stage = 0;
  for (let p = 1; p < n; p *= 2) for (let k = p; k >= 1; k = k / 2) {
    stage++;
    for (let j = k % p; j + k < n; j += 2 * k) for (let i = 0; i < Math.min(k, n - j - k); i++) {
      const a = i + j, b = a + k;
      if (Math.floor(a / (2 * p)) !== Math.floor(b / (2 * p))) continue;
      out.push(`S${stage}_${a} = OR(${now[a]}, ${now[b]})`, `S${stage}_${b} = AND(${now[a]}, ${now[b]})`);
      now[a] = `S${stage}_${a}`; now[b] = `S${stage}_${b}`;
    }
  }
  const W = [0x9669, 0x0F31, 0xA55A, 0x8001, 0x7BDE, 0x1248, 0xF00F, 0x3C97, 0x0100, 0xFEFF, 0x5555, 0xC3A1, 0x00FF, 0x6D2B, 0xE817, 0x2490];
  return lines("# stim " + bits(n, i => stimOf("I" + i, W, i)).join(" "), `# view rows=${n}`,
    bits(n, i => `INPUT(I${i})`), out, bits(n, i => `Z${i} = BUFF(${now[i]})`), bits(n, i => `OUTPUT(Z${i})`));
}
// Kogge–Stone adder: carries meet in a tree instead of walking bit by bit.
const A16 = [1, 65535, 21845, 40000, 32768, 12345, 255, 65535, 4095, 50000, 7, 61680, 30000, 9999, 43690, 1024];
const B16 = [2, 1, 43690, 25535, 32768, 54321, 1, 65535, 61441, 1234, 65529, 3855, 30000, 1, 21846, 64512];
function treeAdder(n) {
  const out = [], g = bits(n, i => `G0_${i}`), p = bits(n, i => `P0_${i}`);
  bits(n, i => out.push(`G0_${i} = AND(A${i}, B${i})`, `P0_${i} = XOR(A${i}, B${i})`));
  for (let d = 1, s = 1; d < n; d *= 2, s++) {
    const g0 = [...g], p0 = [...p];
    for (let i = d; i < n; i++) {
      out.push(`H${s}_${i} = AND(${p0[i]}, ${g0[i - d]})`, `G${s}_${i} = OR(${g0[i]}, H${s}_${i})`);
      g[i] = `G${s}_${i}`;
      if (i >= 2 * d) { out.push(`P${s}_${i} = AND(${p0[i]}, ${p0[i - d]})`); p[i] = `P${s}_${i}`; }
    }
  }
  return lines("# stim " + bits(n, i => [stimOf("A" + i, A16, i), stimOf("B" + i, B16, i)]).flat().join(" "), `# view rows=${n + 1} gap=2.4`,
    bits(n, i => [`INPUT(A${i})`, `INPUT(B${i})`]), out,
    bits(n, i => i ? `S${i} = XOR(P0_${i}, ${g[i - 1]})` : "S0 = BUFF(P0_0)"), `S${n} = BUFF(${g[n - 1]})`,
    bits(n + 1, i => `OUTPUT(S${i})`));
}
// Conway's Life, one register and 23 gates per cell, on an n × n torus.
// Each cell adds its eight neighbours, then keeps totals of 2 (if alive) and 3.
function life(n, alive) {
  const at = (x, y) => `${(x + n) % n}_${(y + n) % n}`;
  return lines(`# view grid=${n} tape=1 cycles=32`, "# init " + alive.map(([x, y]) => `Q_${at(x, y)}=1`).join(" "),
    bits(n, y => bits(n, x => {
      const c = at(x, y), q = (dx, dy) => `Q_${at(x + dx, y + dy)}`, w = k => `${k}_${c}`;
      const full = (k, a, b, d) => [`X${k}_${c} = XOR(${a}, ${b})`, `S${k}_${c} = XOR(X${k}_${c}, ${d})`, `M${k}_${c} = AND(${a}, ${b})`,
        `K${k}_${c} = AND(X${k}_${c}, ${d})`, `C${k}_${c} = OR(M${k}_${c}, K${k}_${c})`];
      return [`${w("Q")} = DFF(${w("N")})`, ...full(1, q(-1, -1), q(0, -1), q(1, -1)), ...full(2, q(-1, 0), q(1, 0), q(-1, 1)),
        `${w("S3")} = XOR(${q(0, 1)}, ${q(1, 1)})`, `${w("C3")} = AND(${q(0, 1)}, ${q(1, 1)})`, ...full(4, w("S1"), w("S2"), w("S3")),
        `${w("U")} = AND(${w("C1")}, ${w("C2")})`, `${w("V")} = AND(${w("C3")}, ${w("C4")})`, `${w("F")} = NOR(${w("U")}, ${w("V")})`,
        `${w("O")} = XOR(${w("C1")}, ${w("C2")}, ${w("C3")}, ${w("C4")})`, `${w("L")} = OR(${w("S4")}, ${w("Q")})`,
        `${w("N")} = AND(${w("O")}, ${w("F")}, ${w("L")})`];
    })));
}
const GROUP = ["life", "multiplier8", "sorter", "rule90", "tree", "rule30", "adder", "flipflop", "ring"];
const A8 = [3, 255, 100, 17, 255, 128, 77, 200, 0, 99, 171, 85, 254, 15, 201, 64];
const B8 = [5, 1, 200, 19, 255, 128, 91, 125, 0, 101, 205, 170, 3, 240, 33, 65];
const num = (v, p, n) => bits(n, i => v(p + i) << i).reduce((a, b) => a + b, 0);
const machines = {
  life: {title: "Conway’s Game of Life", note: "A glider crossing 64 cells made only of gates. The solid shape behind the chip is its past.",
    bench: life(8, [[1, 0], [2, 1], [0, 2], [1, 2], [2, 2]])},
  multiplier8: {title: "8 × 8 array multiplier", note: "The bigger the array, the longer it flickers before the answer lands.", bench: multiplier(8, A8, B8),
    read: v => `${num(v, "A", 8)} × ${num(v, "B", 8)} = ${num(v, "M", 16)}`},
  sorter: {title: "16-input sorting network", note: "Batcher’s network. Whatever goes in, the 1s come out on top.", bench: sorter(16),
    read: v => `${bits(16, i => v("I" + i)).join("")} = ${bits(16, i => v("Z" + i)).join("")}`},
  rule90: {title: "Sierpinski triangle from XOR gates", note: "Rule 90 in 32 cells: one register and one XOR each.", bench: sierpinski(32)},
  tree: {title: "16-bit Kogge–Stone adder", note: "Carries meet in a tree, so 16 bits settle in 10 gate delays.", bench: treeAdder(16),
    read: v => `${num(v, "A", 16)} + ${num(v, "B", 16)} = ${num(v, "S", 17)}`},
  s27: {title: "ISCAS ’89 s27", note: "A published sequential benchmark with three registers.", bench: `# stim G0=0110100110010110 G1=0011010011100101 G2=0101100010110010 G3=0001011101001101
INPUT(G0)
INPUT(G1)
INPUT(G2)
INPUT(G3)
OUTPUT(G17)
G5 = DFF(G10)
G6 = DFF(G11)
G7 = DFF(G13)
G14 = NOT(G0)
G17 = NOT(G11)
G8 = AND(G14, G6)
G15 = OR(G12, G8)
G16 = OR(G3, G8)
G9 = NAND(G16, G15)
G10 = NOR(G14, G11)
G11 = NOR(G5, G9)
G12 = NOR(G1, G7)
G13 = NOR(G2, G12)`},
  adder: {title: "4-bit ripple-carry adder", note: "Watch the carry walk from bit 0 to bit 3.", bench: adder(4),
    read: v => `${num(v, "A", 4)} + ${num(v, "B", 4)} = ${num(v, "S", 4) + 16 * v("C4")}`},
  multiplier: {title: "4 × 4 array multiplier", note: "Uneven path lengths produce many glitches.", bench: multiplier(4),
    read: v => `${num(v, "A", 4)} × ${num(v, "B", 4)} = ${num(v, "M", 8)}`},
  counter: {title: "4-bit synchronous counter", note: "Counts on each clock edge while EN is 1.", bench: `# stim EN=1111111111110011
INPUT(EN)
Q0 = DFF(D0)
Q1 = DFF(D1)
Q2 = DFF(D2)
Q3 = DFF(D3)
T1 = AND(EN, Q0)
T2 = AND(T1, Q1)
T3 = AND(T2, Q2)
D0 = XOR(Q0, EN)
D1 = XOR(Q1, T1)
D2 = XOR(Q2, T2)
D3 = XOR(Q3, T3)
OUTPUT(Q0)
OUTPUT(Q1)
OUTPUT(Q2)
OUTPUT(Q3)`, read: v => `count = ${num(v, "Q", 4)}`},
  lfsr: {title: "4-bit linear-feedback register", note: "Visits 15 states before it repeats.", bench: `Q0 = DFF(F)
Q1 = DFF(Q0)
Q2 = DFF(Q1)
Q3 = DFF(Q2)
F = XNOR(Q3, Q2)
OUTPUT(Q3)`, read: v => `state = ${num(v, "Q", 4)}`},
  rule30: {title: "Rule 30 in hardware", note: "Sixteen registers in a ring, one XOR and one OR per cell.", bench: ruleRing(16)},
  flipflop: {title: "Edge-triggered D flip-flop", note: "Six NAND gates. Q copies D only when CLK rises.", bench: `# init N2=1 N3=1 QN=1
# stim CLK=01010101 D=1110001011100010
INPUT(D)
INPUT(CLK)
N1 = NAND(N4, N2)
N2 = NAND(N1, CLK)
N3 = NAND(N2, CLK, N4)
N4 = NAND(N3, D)
Q = NAND(N2, QN)
QN = NAND(Q, N3)
OUTPUT(Q)
OUTPUT(QN)`},
  ring: {title: "Ring oscillator", note: "Five inverting gates in a loop. EN = 1 lets it run without a clock.", bench: `# stim EN=0111111100011111
INPUT(EN)
R0 = NAND(EN, R4)
R1 = NOT(R0)
R2 = NOT(R1)
R3 = NOT(R2)
R4 = NOT(R3)
OUTPUT(R4)`},
  c17: {title: "ISCAS ’85 c17", note: "The smallest published combinational benchmark: six NAND gates.", bench: `INPUT(1)
INPUT(2)
INPUT(3)
INPUT(6)
INPUT(7)
OUTPUT(22)
OUTPUT(23)
10 = NAND(1, 3)
11 = NAND(3, 6)
16 = NAND(2, 11)
19 = NAND(11, 7)
22 = NAND(10, 16)
23 = NAND(16, 19)`}
};

// Place nets in columns by rank. Wires that span columns get a slot in each
// one they cross; wires that go backwards use lanes beneath the schematic.
// Lay cells out as they sit on the board: a register plate with its gates on
// top. Wires that wrap round the torus stop at the edge of the board.
function boardLayout(c, sim, n) {
  const PITCH = 3.2, half = n * PITCH / 2, cells = c.nets.map(x => x.name.match(/_(\d+)_(\d+)$/));
  if (cells.some(m => !m || m[1] >= n || m[2] >= n)) return null;
  const used = new Map(), nodes = c.nets.map((x, i) => {
    const gx = Number(cells[i][1]), gy = Number(cells[i][2]), r = sim.rank[i], key = [gx, gy, r].join();
    const k = used.get(key) || 0; used.set(key, k + 1);
    const cx = (gx + .5) * PITCH - half, cy = half - (gy + .5) * PITCH;
    return {net: i, kind: x.kind, gx, gy, cx, cy, plate: r === 0, k: .32,
      x: r ? cx - 1.25 + .3 * r : cx, y: r ? cy + 1 - .4 * k - (r % 2) * .08 : cy};
  });
  const wires = [], seen = new Set(), clip = v => Math.max(-half - .4, Math.min(half + .4, v));
  function line(net, x0, y0, x1, y1) {
    [x0, x1, y0, y1] = [x0, x1, y0, y1].map(clip);
    if (Math.abs(x0 - x1) + Math.abs(y0 - y1) < 1e-6) return;
    const key = [net, x0, y0, x1, y1].map(v => v.toFixed(3)).join();
    if (!seen.has(key)) { seen.add(key); wires.push({net, x0, y0, x1, y1}); }
  }
  const wrap = d => ((d + n + (n >> 1)) % n) - (n >> 1);
  c.nets.forEach((x, i) => x.from.forEach((j, pin) => {
    const a = nodes[j], b = nodes[i];
    // Put the source beside the sink, going round the board if that is nearer.
    const ax = b.cx - wrap(b.gx - a.gx) * PITCH + (a.x - a.cx), ay = b.cy + wrap(b.gy - a.gy) * PITCH + (a.y - a.cy);
    const px = b.plate ? b.cx + 1.4 : b.x - .1, py = b.plate ? b.y : b.y + .1 * ((x.from.length - 1) / 2 - pin);
    const sx = a.plate ? ax - 1.38 : ax + .1, sy = a.plate ? ay + 1.3 : ay, turn = b.plate ? px : px - .05 - .03 * pin;
    line(j, sx, sy, turn, sy); line(j, turn, sy, turn, py); line(j, turn, py, px, py);
  }));
  return {nodes, wires, width: 2 * half, height: 2 * half, board: true};
}
function layout(c, sim) {
  const {rows = 0, gap: rowGap = 1.2, grid = 0} = c.view, board = grid && boardLayout(c, sim, grid);
  return board || schematic(c, sim, rows, rowGap);
}
// `rows` puts names ending in the same number on the same row.
function schematic(c, sim, rows, rowGap) {
  const {rank, depth} = sim, last = depth + 1, cols = bits(last + 1, () => []);
  const nodes = c.nets.map((n, i) => ({net: i, kind: n.kind, r: rank[i], up: [], down: []}));
  nodes.forEach(n => cols[n.r].push(n));
  const pass = new Map(), links = [], back = [];
  function reach(net, r) { // the node carrying `net` out of column r
    if (r === rank[net]) return nodes[net];
    const key = net + "@" + r;
    if (!pass.has(key)) {
      const d = {net, kind: "PASS", r, up: [], down: []}, p = reach(net, r - 1);
      pass.set(key, d); cols[r].push(d); links.push({a: p, b: d}); p.down.push(d); d.up.push(p);
    }
    return pass.get(key);
  }
  function join(net, node, pin, pins) {
    if (node.kind === "DFF" || rank[net] >= node.r) { back.push({net, b: node, pin, pins}); return; }
    const a = reach(net, node.r - 1);
    links.push({a, b: node, pin, pins}); a.down.push(node); node.up.push(a);
  }
  c.nets.forEach((n, i) => n.from.forEach((j, k) => join(j, nodes[i], k, n.from.length)));
  for (const i of c.outputs) {
    const o = {net: i, kind: "OUTPUT", r: last, up: [], down: []};
    cols[last].push(o); nodes.push(o); join(i, o, 0, 1);
  }
  const gap = (a, b) => a.kind === "PASS" && b.kind === "PASS" ? .34 : a.kind === "PASS" || b.kind === "PASS" ? .72 : 1.12;
  function pack(col) {
    let y = 0;
    const at = col.map((n, k) => k ? y += gap(col[k - 1], n) : 0);
    const shift = col.reduce((s, n, k) => s + (n.want ?? n.y ?? at[k]) - at[k], 0) / (col.length || 1);
    col.forEach((n, k) => n.y = at[k] + shift);
  }
  // Closest positions to `want` that keep the order and the gaps, by merging
  // neighbours that collide. Crossing wires weigh more, which keeps them straight.
  function settle(col) {
    const blocks = [];
    let off = 0;
    col.forEach((n, i) => {
      if (i) off += gap(col[i - 1], n);
      n.off = off;
      const w = n.kind === "PASS" ? 6 : 1;
      blocks.push({w, s: w * (n.want - off), ns: [n]});
      while (blocks.length > 1 && blocks.at(-2).s / blocks.at(-2).w > blocks.at(-1).s / blocks.at(-1).w) {
        const b = blocks.pop(), a = blocks.at(-1);
        a.w += b.w; a.s += b.s; a.ns.push(...b.ns);
      }
    });
    for (const b of blocks) for (const n of b.ns) n.y = b.s / b.w + n.off;
  }
  cols.forEach(pack);
  const mean = ns => ns.reduce((s, n) => s + n.y, 0) / ns.length;
  if (rows) for (const col of cols) {
    for (const n of col) {
      const name = c.nets[n.net].name, row = Number(name.match(/\d+$/)?.[0] ?? 0) % rows;
      n.want = rowGap * row + (n.kind === "PASS" ? name[0] === "Q" ? .55 : .35 : name[0] === "B" || name[0] === "P" ? rowGap / 3 : 0);
    }
    col.sort((a, b) => a.want - b.want);
    settle(col);
  } else for (let k = 0; k < 24; k++) {
    const forward = k % 2 === 0;
    for (const col of forward ? cols : [...cols].reverse()) {
      for (const n of col) { const near = forward ? n.up : n.down; n.want = near.length ? mean(near) : n.y; }
      if (k < 16) col.sort((a, b) => a.want - b.want);
      settle(col);
    }
  }
  // Close horizontal bands that no net uses.
  const ys = [...new Set(cols.flat().map(n => n.y))].sort((a, b) => a - b), to = new Map();
  ys.forEach((y, i) => to.set(y, i ? to.get(ys[i - 1]) + Math.min(.8, y - ys[i - 1]) : 0));
  cols.flat().forEach(n => n.y = to.get(n.y));
  const lanes = [...new Set(back.map(e => e.net))], use = bits(last + 2, () => []);
  const lane = (r, net) => { const u = use[r + 1]; let k = u.indexOf(net); if (k < 0) k = u.push(net) - 1; return k; };
  for (const e of links) lane(e.a.r, e.a.net);
  for (const e of back) { lane(rank[e.net], e.net); lane(e.b.r - 1, e.net); }
  const start = [], GATE = .9, tall = Math.max(...to.values()) + .15 * lanes.length + 1;
  const natural = use.reduce((s, u) => s + .54 + .1 * Math.max(0, u.length - 1), 0) + GATE * (last + 1);
  const extra = Math.max(0, 1.5 * tall - natural) / (last + 1); // widen tall, narrow circuits
  let x = 0;
  for (let r = -1; r <= last; r++) {
    start[r + 1] = x + .22 + (r < 0 ? 0 : extra / 2);
    x += .44 + .1 * Math.max(0, use[r + 1].length - 1) + (r < 0 ? 0 : .1 + extra);
    if (r < last) { cols[r + 1].forEach(n => n.x = x + GATE / 2); x += GATE; }
  }
  const width = x, all = cols.flat(), top = Math.min(...all.map(n => n.y)), bottom = Math.max(...all.map(n => n.y));
  const height = bottom - top + .15 * lanes.length + 1;
  const mx = width / 2, my = (top + bottom + .15 * lanes.length) / 2;
  const cx = v => v - mx, cy = v => my - v;
  const chan = (r, net) => cx(start[r + 1] + .1 * lane(r, net));
  all.forEach(n => { n.x = cx(n.x); n.y = cy(n.y); });
  const wires = [], seen = new Set();
  function line(net, x0, y0, x1, y1) {
    if (Math.abs(x0 - x1) + Math.abs(y0 - y1) < 1e-6) return;
    const key = [net, x0, y0, x1, y1].map(v => v.toFixed(3)).join();
    if (!seen.has(key)) { seen.add(key); wires.push({net, x0, y0, x1, y1}); }
  }
  // Order pins by the height of their source, which removes easy crossings.
  const pinY = new Map(), group = new Map();
  for (const e of [...links, ...back]) if (e.b.kind !== "PASS") {
    if (!group.has(e.b)) group.set(e.b, []);
    group.get(e.b).push(e);
  }
  for (const [n, es] of group) {
    es.sort((p, q) => (q.a ? q.a.y : -1e9) - (p.a ? p.a.y : -1e9));
    es.forEach((e, k) => pinY.set(e, n.y + (es.length === 1 ? 0 : .42 * (.5 - k / (es.length - 1)))));
  }
  for (const n of pass.values()) line(n.net, n.x - GATE / 2, n.y, n.x + GATE / 2, n.y);
  for (const e of links) {
    const ch = chan(e.a.r, e.a.net), y = pinY.get(e) ?? e.b.y;
    line(e.a.net, e.a.x + (e.a.kind === "PASS" ? GATE / 2 : .3), e.a.y, ch, e.a.y);
    line(e.a.net, ch, e.a.y, ch, y);
    line(e.a.net, ch, y, e.b.x - (e.b.kind === "PASS" ? GATE / 2 : .25), y);
  }
  for (const e of back) {
    const a = nodes[e.net], c0 = chan(a.r, e.net), c1 = chan(e.b.r - 1, e.net), y = pinY.get(e);
    const low = cy(bottom + .8 + .15 * lanes.indexOf(e.net));
    line(e.net, a.x + .3, a.y, c0, a.y); line(e.net, c0, a.y, c0, low);
    line(e.net, c0, low, c1, low); line(e.net, c1, low, c1, y); line(e.net, c1, y, e.b.x - .25, y);
  }
  return {nodes, wires, width, height};
}

// Every net that can influence `i`, through registers as well.
function cone(c, i) {
  const seen = new Set([i]), todo = [i];
  while (todo.length) for (const j of c.nets[todo.pop()].from) if (!seen.has(j)) { seen.add(j); todo.push(j); }
  return seen;
}
// ---- view ----

const SHADE = {
  bg: [.035, .055, .09], one: [.36, .95, .78], zero: [.27, .40, .60], glitch: [1, .55, .22],
  body: [.30, .42, .60], reg: [.50, .43, .85], pin: [.30, .48, .60], edge: [.27, .37, .52]
};
// A gate outline is every x between left(y) and right(y), for y from -1 to 1.
const SHAPES = {
  box: [() => -.5, () => .5],
  and: [() => -.45, y => -.02 + .47 * Math.sqrt(1 - y * y)],
  or: [y => -.42 + .2 * (1 - y * y), y => .47 - .55 * Math.abs(y) ** 2.2],
  arc: [y => -.56 + .2 * (1 - y * y), y => -.5 + .2 * (1 - y * y)],
  not: [() => -.42, y => .38 - .8 * Math.abs(y)],
  dot: [y => -.5 * Math.sqrt(1 - y * y), y => .5 * Math.sqrt(1 - y * y)]
};
const PARTS = {
  AND: ["and"], NAND: ["and", "dot"], OR: ["or"], NOR: ["or", "dot"], XOR: ["or", "arc"], XNOR: ["or", "arc", "dot"],
  NOT: ["not", "dot"], BUFF: ["not"], DFF: ["box"], INPUT: ["box"], OUTPUT: ["box"]
};
function extrude([left, right], n) {
  const out = [];
  const tri = (a, b, c) => {
    const u = b.map((v, i) => v - a[i]), w = c.map((v, i) => v - a[i]);
    const m = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]], l = Math.hypot(...m);
    if (l > 1e-9) for (const p of [a, b, c]) out.push(...p, ...m.map(v => v / l));
  };
  const quad = (a, b, c, d) => { tri(a, b, c); tri(a, c, d); };
  const rows = Array.from({length: n + 1}, (_, k) => { const y = -Math.cos(Math.PI * k / n); return [left(y), Math.max(left(y), right(y)), y / 2]; });
  for (let k = 0; k < n; k++) {
    const [l0, r0, y0] = rows[k], [l1, r1, y1] = rows[k + 1], f = .5, b = -.5;
    quad([l0, y0, f], [r0, y0, f], [r1, y1, f], [l1, y1, f]);
    quad([r0, y0, b], [l0, y0, b], [l1, y1, b], [r1, y1, b]);
    quad([r0, y0, f], [r0, y0, b], [r1, y1, b], [r1, y1, f]);
    quad([l0, y0, b], [l0, y0, f], [l1, y1, f], [l1, y1, b]);
  }
  const [l0, r0] = rows[0], [l1, r1] = rows[n];
  quad([l0, -.5, -.5], [r0, -.5, -.5], [r0, -.5, .5], [l0, -.5, .5]);
  quad([l1, .5, .5], [r1, .5, .5], [r1, .5, -.5], [l1, .5, -.5]);
  return new Float32Array(out);
}
function painter(canvas) {
  const gl = canvas.getContext("webgl2", {antialias: true});
  if (!gl) return null;
  const vs = `#version 300 es
  layout(location=0) in vec3 p; layout(location=1) in vec3 n;
  layout(location=2) in vec3 at; layout(location=3) in vec3 size; layout(location=4) in vec4 color;
  uniform mat4 m; uniform float far; out vec3 vn; out vec4 vc; out float fog;
  void main(){ vec3 q=at+p*size; gl_Position=m*vec4(q,1.); vn=normalize(n/size); vc=color; fog=clamp(-q.z/far,0.,1.); }`;
  const fs = `#version 300 es
  precision highp float; in vec3 vn; in vec4 vc; in float fog; uniform vec3 bg; uniform vec3 light; out vec4 o;
  void main(){ float d=.42+.58*max(0.,dot(normalize(vn),light)); vec3 c=vc.rgb*mix(d,1.,vc.a); o=vec4(mix(c,bg,fog*.6),1.); }`;
  const prog = gl.createProgram();
  for (const [type, text] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) {
    const s = gl.createShader(type);
    gl.shaderSource(s, text); gl.compileShader(s); gl.attachShader(prog, s);
  }
  gl.linkProgram(prog);
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(prog) || "Shader error");
  const uni = k => gl.getUniformLocation(prog, k), m = uni("m"), far = uni("far"), bg = uni("bg"), light = uni("light");
  const mesh = {};
  for (const [k, s] of Object.entries(SHAPES)) {
    const data = extrude(s, k === "box" ? 1 : 18), vao = gl.createVertexArray(), buf = gl.createBuffer();
    gl.bindVertexArray(vao);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
    for (const i of [0, 1]) { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, 3, gl.FLOAT, false, 24, 12 * i); }
    gl.bindBuffer(gl.ARRAY_BUFFER, buf);
    [[2, 3, 0], [3, 3, 12], [4, 4, 24]].forEach(([i, n, off]) => {
      gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, gl.FLOAT, false, 40, off); gl.vertexAttribDivisor(i, 1);
    });
    mesh[k] = {vao, buf, count: data.length / 6};
  }
  return (lists, matrix, depth) => {
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.clearColor(...SHADE.bg, 1); gl.enable(gl.DEPTH_TEST);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.useProgram(prog);
    gl.uniformMatrix4fv(m, false, matrix); gl.uniform1f(far, depth); gl.uniform3fv(bg, SHADE.bg);
    gl.uniform3fv(light, [.36, .6, .71]);
    for (const k in lists) if (lists[k].length) {
      gl.bindVertexArray(mesh[k].vao); gl.bindBuffer(gl.ARRAY_BUFFER, mesh[k].buf);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(lists[k]), gl.DYNAMIC_DRAW);
      gl.drawArraysInstanced(gl.TRIANGLES, 0, mesh[k].count, lists[k].length / 10);
    }
  };
}
// Column-major projection × view for an orbit around `mid`.
function camera(yaw, pitch, dist, mid, aspect) {
  const [cy, sy, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
  const r = [cy, 0, -sy], u = [-sy * sp, cp, -cy * sp], f = [sy * cp, sp, cy * cp]; // f points at the viewer
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const t = [-dot(r, mid), -dot(u, mid), -dot(f, mid) - dist];
  const k = 1 / Math.tan(.33), near = dist * .02, far = dist * 8, A = (far + near) / (near - far), B = 2 * far * near / (near - far);
  const out = [];
  for (let c = 0; c < 4; c++) {
    const [x, y, z] = c < 3 ? [r[c], u[c], f[c]] : t;
    out.push(k / aspect * x, k * y, A * z + (c === 3 ? B : 0), -z);
  }
  return out;
}

function mountMachine(host, first = "adder", page = true) {
  const $ = id => host.querySelector("#" + id);
  const canvas = $("view"), over = $("labels"), draw = painter(canvas);
  let key, circuit, stim, sim, plan, time = 0, playing = false, picked = null, near = null, shown = 4, tape = false, CYCLES = 16, allInputs = false;
  let film = null, yaw = -.62, pitch = .3, zoom = 1, pending = 0, last = 0, spots = [];
  if (!draw) $("nogl").hidden = false;

  const request = () => { if (!pending) pending = requestAnimationFrame(frame); };
  const tick = () => Math.min(sim.T - 1, Math.floor(time + 1e-6));
  const cycle = () => Math.floor(tick() / sim.period);
  function rerun() { sim = simulate(circuit, stim, CYCLES); }
  function use(bench, name) {
    const c = parseBench(bench), count = cyclesOf(c), s = defaultStim(c, count), result = simulate(c, s, count), l = layout(c, result);
    CYCLES = count; tape = !!c.view.tape; shown = tape ? Math.min(32, count) : 4;
    circuit = c; stim = s; sim = result; plan = l; key = name; time = 0; picked = near = null; zoom = 1; allInputs = false;
    $("error").textContent = "";
    const m = machines[key];
    $("note").textContent = m ? m.note : "Your netlist.";
    if ($("drift")) $("drift").hidden = key !== "rule30" || !page;
    const gates = c.nets.filter(n => n.kind !== "INPUT" && n.kind !== "DFF").length, regs = c.nets.filter(n => n.kind === "DFF").length;
    $("stats").textContent = `${gates} gate${gates === 1 ? "" : "s"} · ${regs} register${regs === 1 ? "" : "s"} · ` +
      (sim.cyclic ? "contains a feedback loop" : `longest path ${sim.depth} gate delay${sim.depth === 1 ? "" : "s"}`);
    $("bench").value = bench;
    $("scrub").max = sim.T - 1;
    $("speed").value = sim.T > 310 ? "20" : "6";
    panel(); request();
  }

  // Waveforms. Input rows are buttons, one per cycle.
  function panel() {
    const order = [...circuit.nets.keys()], of = k => order.filter(i => circuit.nets[i].kind === k);
    const outs = [...new Set(circuit.outputs)].filter(i => !["INPUT", "DFF"].includes(circuit.nets[i].kind));
    const box = $("waves");
    box.replaceChildren();
    const add = (title, list, most = 24) => {
      if (!list.length) return;
      const h = document.createElement("h3"); h.textContent = title; box.append(h);
      if (list.length > most) h.textContent += ` · first ${most} of ${list.length}`;
      for (const i of list.slice(0, most)) {
        const row = document.createElement("div"), name = document.createElement("button"), track = document.createElement("div");
        row.className = "wave"; name.className = "name"; track.className = "track"; row.dataset.net = i;
        name.textContent = circuit.nets[i].name; name.title = "Highlight " + circuit.nets[i].name;
        name.onclick = () => pick(picked === i ? null : i);
        const cv = document.createElement("canvas"); track.append(cv);
        if (circuit.nets[i].kind === "INPUT") for (let k = 0; k < CYCLES; k++) {
          const b = document.createElement("button"); b.className = "bit";
          b.style.left = 100 * k / CYCLES + "%"; b.style.width = 100 / CYCLES + "%";
          const label = () => { b.setAttribute("aria-label", `${circuit.nets[i].name}, cycle ${k}: ${stim[i][k]}`); b.setAttribute("aria-pressed", !!stim[i][k]); };
          label();
          b.onclick = () => { stim[i][k] ^= 1; label(); rerun(); paintWaves(); request(); };
          track.append(b);
        }
        row.append(name, track); box.append(row);
      }
    };
    // Every input can be flipped. A long list waits for a click, as each row costs a canvas.
    const ins = of("INPUT"), few = allInputs ? ins.length : 64;
    add("Inputs · click a cycle to flip it", ins, few);
    if (ins.length > few) {
      const more = document.createElement("button"); more.id = "more"; more.textContent = `Show all ${ins.length} inputs`;
      more.onclick = () => { allInputs = true; panel(); request(); $("waves").querySelectorAll(".name")[few].focus(); };
      box.append(more);
    }
    add("Registers", of("DFF"));
    add("Outputs", outs);
    const line = document.createElement("div"); line.id = "playhead"; box.append(line);
    paintWaves(); marks();
  }
  function paintWaves() {
    const dpr = Math.min(2, devicePixelRatio || 1);
    for (const cv of $("waves").querySelectorAll("canvas")) {
      const i = Number(cv.closest(".wave").dataset.net), w = cv.clientWidth, h = cv.clientHeight, g = cv.getContext("2d");
      if (!w) continue;
      cv.width = w * dpr; cv.height = h * dpr; g.scale(dpr, dpr);
      g.fillStyle = "#1a283b";
      for (let k = 1; k < CYCLES; k++) g.fillRect(w * k / CYCLES, 0, 1, h);
      let y = null;
      for (const r of sim.runs[i]) {
        const x0 = w * r.a / sim.T, x1 = w * r.b / sim.T, yy = r.v ? 5 : h - 5;
        g.fillStyle = r.glitch ? "#ff9a4d" : r.v ? "#70edca" : "#56708f";
        if (r.v) { g.globalAlpha = .16; g.fillRect(x0, 5, x1 - x0, h - 10); g.globalAlpha = 1; }
        g.fillRect(x0, yy - 1, Math.max(1, x1 - x0), 2);
        if (y !== null) g.fillRect(x0 - .5, 4, 1, h - 8);
        y = yy;
      }
    }
  }
  function marks() {
    for (const r of $("waves").querySelectorAll(".wave")) r.classList.toggle("on", Number(r.dataset.net) === picked);
    for (const b of $("trail").querySelectorAll("button")) b.setAttribute("aria-pressed", Number(b.value) === shown);
    $("tape").setAttribute("aria-pressed", tape); $("tape").hidden = !circuit.nets.some(n => n.kind === "DFF");
  }
  function pick(i) { picked = i; marks(); request(); }

  // Settled means no net changes again before the next clock edge.
  function quiet(t) {
    const end = (Math.floor(t / sim.period) + 1) * sim.period;
    for (let u = t + 1; u < end; u++) if (sim.waves.some(w => w[u] !== w[t])) return false;
    return true;
  }
  // An arrow, not an equals sign, while the answer is still on its way.
  function reading(t) {
    const s = machines[key]?.read?.(n => sim.waves[circuit.byName.get(n)][t]) ?? "";
    return quiet(t) ? s : s.replace(" = ", " → ");
  }
  function status() {
    const t = tick(), k = cycle(), v = i => sim.waves[i][t];
    const done = quiet(t);
    $("read").textContent = reading(t);
    $("state").textContent = done ? "settled" : sim.cyclic ? "switching" : "still settling";
    $("state").className = done ? "ok" : "busy";
    $("when").textContent = `Cycle ${k} · gate delay ${t % sim.period} of ${sim.period}`;
    $("glitch").textContent = sim.glitches === null ? "" : `${sim.glitches} glitch${sim.glitches === 1 ? "" : "es"} in ${CYCLES} cycles`;
    const i = picked ?? near;
    if (i === null) $("detail").textContent = "Select a gate to trace what feeds it.";
    else {
      const n = circuit.nets[i], flips = sim.runs[i].length - 1;
      $("detail").textContent = `${n.name} = ${n.kind === "INPUT" ? "input" : `${n.kind}(${n.from.map(j => circuit.nets[j].name).join(", ")})`} · now ${v(i)} · switches ${flips} time${flips === 1 ? "" : "s"}`;
    }
    $("scrub").value = t;
    $("scrub").setAttribute("aria-valuetext", $("when").textContent);
    $("play").textContent = playing ? "Pause" : "Play";
    const track = $("waves").querySelector(".track"), head = $("playhead");
    if (track && head) head.style.left = track.offsetLeft + track.clientWidth * (time / sim.T) + "px";
  }

  function frame(now) {
    pending = 0;
    if (!host.isConnected) { playing = false; return; }
    if (playing) {
      time += Math.min(.1, (now - last) / 1000) * Number($("speed").value);
      if (time >= sim.T - 1) { time = sim.T - 1; playing = false; }
    }
    last = now;
    status();
    if (draw) scene();
    if (playing) request();
  }
  function scene() {
    const dpr = film ? 1 : Math.min(2, devicePixelRatio || 1), w = film?.w ?? canvas.clientWidth, h = film?.h ?? canvas.clientHeight;
    const big = film ? h / 560 : 1; // text scale for exported frames
    if (!w) return;
    for (const c of [canvas, over]) if (c.width !== Math.round(w * dpr) || c.height !== Math.round(h * dpr)) {
      c.width = Math.round(w * dpr); c.height = Math.round(h * dpr);
    }
    const t = tick(), lists = Object.fromEntries(Object.keys(SHAPES).map(k => [k, []]));
    const size = Math.max(plan.width, plan.height), depth = Math.max(8, size * (plan.board ? 1.5 : 1.05)), dz = depth / (shown * sim.period);
    const bold = plan.board ? 1 : Math.max(1, size / 24); // keep wires visible in large circuits
    const from = Math.max(0, time - shown * sim.period), focus = picked === null ? null : cone(circuit, picked);
    const dim = (c, i) => focus && !focus.has(i) ? c.map((v, k) => v * .22 + SHADE.bg[k] * .78) : c;
    const put = (k, x, y, z, sx, sy, sz, c, glow) => lists[k].push(x, y, z, sx, sy, sz, c[0], c[1], c[2], glow);
    const level = i => {
      const r = sim.runs[i].find(q => t < q.b);
      return r.glitch ? SHADE.glitch : r.v ? SHADE.one : SHADE.zero;
    };
    const colors = circuit.nets.map((_, i) => dim(level(i), i));
    for (const e of plan.wires) {
      const on = sim.waves[e.net][t], a = (on ? .075 : .045) * (plan.board ? .45 : bold), z = -.03 * (e.net % 5) * (plan.board ? .4 : 1);
      put("box", (e.x0 + e.x1) / 2, (e.y0 + e.y1) / 2, z, Math.abs(e.x1 - e.x0) + a, Math.abs(e.y1 - e.y0) + a, a, colors[e.net], .75);
    }
    for (const n of plan.nodes) {
      const i = n.net, on = sim.waves[i][t], fresh = t > 0 && sim.waves[i][t] !== sim.waves[i][t - 1] && time - t < 1;
      const pin = n.kind === "INPUT" || n.kind === "OUTPUT";
      const base = n.kind === "DFF" ? SHADE.reg : pin ? SHADE.pin : SHADE.body;
      const lit = level(i), mix = on ? .55 : 0;
      let c = base.map((v, k) => v * (1 - mix) + lit[k] * mix);
      if (fresh) c = c.map((v, k) => v * .45 + (lit === SHADE.glitch ? lit[k] : .95) * .55);
      c = dim(c, i);
      if (n.plate) put("box", n.x, n.y, -.2, 2.94, 2.94, .1, dim(on ? SHADE.one.map(v => v * .5) : SHADE.body.map(v => v * .32), i), .5);
      const f = n.k ?? 1, inv = PARTS[n.kind].includes("dot"), s = pin ? .5 : .86;
      if (!n.plate) for (const p of PARTS[n.kind]) {
        if (p === "dot") put("dot", n.x + .36 * f, n.y, 0, .17 * f, .17 * f, .24 * f, c, on ? .6 : .1);
        else put(p, n.x - (inv ? .06 * f : 0), n.y, 0, (inv && p !== "box" ? .78 : s) * f, (pin ? .34 : .74) * f, (pin ? .22 : .28) * f, c, on ? .5 : .08);
      }
      if (i === picked && !pin && !plan.board) put("box", n.x, n.y - .47, 0, .8, .04, .28, SHADE.one, 1);
      if (n.kind === "OUTPUT" || tape && n.kind !== "DFF") continue;
      // The past of this net, receding from its gate.
      for (const r of sim.runs[i]) {
        const a = Math.max(r.a, from), b = Math.min(r.b, time);
        if (b <= a || r.a > time) continue;
        const z0 = -.2 - (time - b) * dz, len = (b - a) * dz, thick = (r.v ? .15 : .035) * bold;
        const col = r.glitch ? SHADE.glitch : r.v ? SHADE.one.map(v => v * .85) : SHADE.edge;
        if (n.plate) {
          if (r.v) put("box", n.x, n.y, z0 - len / 2 - .1, 2.94, 2.94, Math.max(.02, len - .04), dim(SHADE.one, i), .3);
          continue;
        }
        put("box", n.x + .12, n.y, z0 - len / 2, r.v ? .2 * bold : thick, r.v ? tape ? .62 : .15 * bold : thick, Math.max(.02, len - (r.v ? .02 : 0)), dim(tape && r.v ? SHADE.one : col, i), tape ? .5 : .3);
      }
    }
    const floor = -plan.height / 2 - .25, text = [];
    for (let k = Math.ceil(from / sim.period); k * sim.period <= time; k++) {
      const z = -.2 - (time - k * sim.period) * dz;
      put("box", 0, floor, z, plan.width, .03, .03, SHADE.edge, .6);
      const side = Math.sin(yaw) < 0 ? -1 : 1;
      if (k % (shown > 16 ? 4 : 1) === 0) text.push([`${k}`, side * (plan.width / 2 + .3), floor, z, "#8fa6c2", 11, side < 0 ? "right" : "left"]);
    }
    for (const x of [-1, 1]) put("box", x * plan.width / 2, floor, -depth / 2 - .2, .03, .03, depth, SHADE.edge, .5);
    // Centre and fit the schematic together with its visible past.
    const aspect = w / h, k = 1 / Math.tan(.33), corners = [];
    const [cx, sx, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
    for (const X of [-1, 1]) for (const Y of [-1, 1]) for (const Z of [0, -depth]) {
      const p = [X * (plan.width / 2 + .7), Y * (plan.height / 2 + .4), Z];
      corners.push([p[0] * cx - p[2] * sx, -p[0] * sx * sp + p[1] * cp - p[2] * cx * sp, p[0] * sx * cp + p[1] * sp + p[2] * cx * cp]);
    }
    let dist = 3 * (size + depth), u0 = 0, v0 = 0;
    for (let round = 0; round < 12; round++) {
      const us = corners.map(([u, , f]) => (u - u0) / (dist - f)), vs = corners.map(([, v, f]) => (v - v0) / (dist - f));
      u0 += (Math.min(...us) + Math.max(...us)) / 2 * dist; v0 += (Math.min(...vs) + Math.max(...vs)) / 2 * dist;
      dist = Math.max(...corners.map(([u, v, f]) => f + 1.06 * k * Math.max(Math.abs(u - u0) / aspect, Math.abs(v - v0) * 1.1)));
    }
    if (film) { v0 += dist * .035; dist *= 1.1; } // leave room for the caption
    const mid = [u0 * cx - v0 * sx * sp, v0 * cp, -u0 * sx - v0 * cx * sp];
    const m = camera(yaw, pitch, dist / zoom, mid, aspect);
    draw(lists, m, depth);
    const project = (x, y, z) => {
      const q = [0, 1, 3].map(r => m[r] * x + m[4 + r] * y + m[8 + r] * z + m[12 + r]);
      return q[2] > 0 ? [(q[0] / q[2] + 1) / 2 * w, (1 - q[1] / q[2]) / 2 * h] : null;
    };
    const g = over.getContext("2d");
    g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, w, h); g.textBaseline = "middle";
    spots = [];
    const a = project(0, 0, 0), b = project(0, 1, 0), unit = a && b ? Math.hypot(a[0] - b[0], a[1] - b[1]) : 0;
    for (const n of plan.nodes) {
      const p = project(n.x, n.y, .15);
      if (!p) continue;
      spots.push([p[0], p[1], n.net]);
      const name = circuit.nets[n.net].name, hot = n.net === picked || n.net === near;
      if (n.kind === "INPUT") text.push([name, n.x - .4, n.y, .1, "#dbe7f6", 12, "right"]);
      else if (n.kind === "OUTPUT") !(tape && Math.cos(yaw) < .55) && text.push([name, n.x + .4, n.y, .1, "#dbe7f6", 12, "left"]);
      else if (hot || unit > 58 * big || (n.kind === "DFF" && !n.plate && unit > 22 * big)) text.push([name, n.x - .04, n.y, .16, "#ffffff", 11, "center"]);
    }
    for (const [s, x, y, z, color, px, align] of text) {
      const p = project(x, y, z);
      if (!p) continue;
      g.font = `600 ${Math.min(px * big, Math.max(9 * big, unit * .45))}px ui-monospace, monospace`; g.textAlign = align;
      g.lineWidth = 3 * big; g.strokeStyle = "#0a111cd0"; g.strokeText(s, ...p); g.fillStyle = color; g.fillText(s, ...p);
    }
  }

  // Draw one circuit into a rectangle of another canvas, leaving the page as it was.
  const cache = new Map();
  function shot(g, x, y, sw, sh, o = {}) {
    const keep = [key, circuit, stim, sim, plan, time, picked, near, shown, yaw, pitch, zoom, tape, CYCLES];
    const name = o.name ?? key;
    if (o.name) {
      if (!cache.has(name)) {
        const c = parseBench(machines[name].bench), s = defaultStim(c, cyclesOf(c)), q = simulate(c, s, cyclesOf(c));
        cache.set(name, [c, s, q, layout(c, q)]);
      }
      [circuit, stim, sim, plan] = cache.get(name); key = name; picked = null; CYCLES = cyclesOf(circuit);
      tape = !!circuit.view.tape; shown = tape ? Math.min(32, CYCLES) : 4;
    }
    near = null;
    time = Math.max(0, Math.min(sim.T - 1, o.time ?? (o.phase === undefined ? time : o.phase * (sim.T - 1))));
    tape = o.tape ?? tape; shown = o.shown ?? shown; yaw = o.yaw ?? yaw; pitch = o.pitch ?? pitch; zoom = o.zoom ?? zoom;
    film = {w: sw, h: sh};
    g.save();
    try {
      scene();
      g.drawImage(canvas, x, y, sw, sh); g.drawImage(over, x, y, sw, sh);
      const u = sh / 1080 * (o.text ?? 1), t = tick(), m = machines[key], read = reading(t), done = quiet(t);
      g.textBaseline = "top"; g.fillStyle = "#eaf2ff";
      g.font = `650 ${40 * u}px -apple-system, "Segoe UI", sans-serif`;
      g.fillText(m?.title ?? "Custom circuit", x + 48 * u, y + 40 * u);
      if (read) {
        g.fillStyle = done ? "#70edca" : "#ffb27a"; g.font = `600 ${(read.length > 26 ? 32 : 50) * u}px ui-monospace, monospace`;
        g.fillText(read, x + 48 * u, y + 96 * u);
        const end = x + 72 * u + g.measureText(read).width;
        if (!done) { g.font = `${30 * u}px -apple-system, "Segoe UI", sans-serif`; g.fillText("settling", end, y + (read.length > 26 ? 97 : 111) * u); }
      }
    } finally {
      g.restore(); film = null;
      [key, circuit, stim, sim, plan, time, picked, near, shown, yaw, pitch, zoom, tape, CYCLES] = keep;
    }
  }
  function sheet(w, h) {
    const c = document.createElement("canvas"); c.width = w; c.height = h;
    const g = c.getContext("2d"); g.fillStyle = "#090e17"; g.fillRect(0, 0, w, h);
    return [c, g];
  }
  // All built-in circuits together. `phase` runs from 0 to 1 over the traces.
  function group(g, w, h, phase = .68, turn = 0) {
    g.fillStyle = "#090e17"; g.fillRect(0, 0, w, h);
    const keys = GROUP, n = 3, head = h * .085, cw = w / n, ch = (h - head) / n;
    g.fillStyle = "#eaf2ff"; g.textBaseline = "middle"; g.font = `650 ${h * .034}px -apple-system, "Segoe UI", sans-serif`;
    g.fillText("Nine circuits, one gate delay at a time", w * .018, head / 2);
    g.textAlign = "right"; g.fillStyle = "#9fb4cc"; g.font = `${h * .02}px -apple-system, "Segoe UI", sans-serif`;
    g.fillText("github.com/keithadler/lean-gct", w * .982, head / 2); g.textAlign = "left";
    keys.forEach((name, i) => {
      shot(g, i % n * cw, head + Math.floor(i / n) * ch, Math.floor(cw), Math.floor(ch),
        {name, phase: name === "life" ? phase * .92 : phase, yaw: -.62 + turn, pitch: .3, zoom: 1, ...(name === "rule30" ? {shown: 16, tape: true} : {}), text: 1.55});
    });
    g.fillStyle = "#28364a";
    for (let k = 0; k < n; k++) { if (k) g.fillRect(k * cw, head, 1, h - head); g.fillRect(0, head + k * ch, w, 1); }
  }
  const save = (blob, name) => {
    const a = document.createElement("a"); a.href = URL.createObjectURL(blob); a.download = name; a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1e4);
  };
  const say = s => { $("saved").textContent = s; };
  const picture = (c, name) => c.toBlob(b => { save(b, name); say("Saved " + name); }, "image/png");
  host.film = {shot, group};
  if (!draw) for (const id of ["png", "all", "video"]) $(id).disabled = true;
  $("png").onclick = () => { const [c, g] = sheet(1920, 1080); shot(g, 0, 0, 1920, 1080); picture(c, `circuit-${key}.png`); request(); };
  $("all").onclick = () => { const [c, g] = sheet(2400, 1350); group(g, 2400, 1350); picture(c, "circuits-together.png"); request(); };
  let recorder = null;
  $("video").onclick = () => {
    if (recorder) { recorder.stop(); return; }
    const type = ["video/mp4;codecs=avc1.640028", "video/mp4", "video/webm;codecs=vp9", "video/webm"].find(t => window.MediaRecorder?.isTypeSupported(t));
    if (!type) { say("This browser cannot record video."); return; }
    stop();
    const [c, g] = sheet(1920, 1080), chunks = [], name = key, fps = Number($("speed").value), y0 = yaw;
    const start = performance.now();
    const step = () => {
      if (!recorder) return;
      const s = (performance.now() - start) / 1000, t = s * fps;
      shot(g, 0, 0, 1920, 1080, {time: t, yaw: y0 + .16 * Math.sin(s * .35)});
      if (key !== name || t > sim.T + fps) { recorder.stop(); return; }
      say(`Recording ${Math.min(100, Math.round(100 * t / sim.T))}%. Keep this tab open.`);
      requestAnimationFrame(step);
    };
    recorder = new MediaRecorder(c.captureStream(30), {mimeType: type, videoBitsPerSecond: 12e6});
    recorder.ondataavailable = e => chunks.push(e.data);
    recorder.onstop = () => {
      recorder = null; $("video").textContent = "Save video";
      const file = `circuit-${name}.${type.includes("mp4") ? "mp4" : "webm"}`;
      save(new Blob(chunks, {type: type.split(";")[0]}), file); say("Saved " + file); request();
    };
    recorder.start(); $("video").textContent = "Stop and save"; step();
  };

  // Controls.
  const menu = $("circuit");
  for (const [k, m] of Object.entries(machines)) menu.add(new Option(m.title, k));
  menu.add(new Option("Your netlist", "custom")); menu.options[menu.length - 1].hidden = true;
  const choose = k => { menu.value = k; use(machines[k].bench, k); };
  // Keep the address in step with the circuit. A custom netlist has no address of its own.
  const link = k => {
    if (!page) return;
    const u = new URL(location.href);
    if (k) u.searchParams.set("circuit", k); else u.searchParams.delete("circuit");
    try { history.replaceState(null, "", u); } catch { /* Opaque origins refuse this. */ }
  };
  menu.onchange = () => { choose(menu.value); link(menu.value); };
  const stop = () => { playing = false; };
  $("play").onclick = () => {
    playing = !playing;
    if (playing && time >= sim.T - 1) time = 0;
    last = performance.now(); request();
  };
  const go = t => { stop(); time = Math.max(0, Math.min(sim.T - 1, t)); request(); };
  $("back").onclick = () => go(tick() - 1);
  $("next").onclick = () => go(tick() + 1);
  $("jump").onclick = () => go(tick() < (cycle() + 1) * sim.period - 1 ? (cycle() + 1) * sim.period - 1 : tick() + sim.period);
  $("scrub").oninput = e => go(Number(e.target.value));
  $("trail").onclick = e => { if (e.target.value) { shown = Number(e.target.value); marks(); request(); } };
  $("tape").onclick = () => { tape = !tape; marks(); request(); };
  $("reset").onclick = () => { yaw = -.62; pitch = .3; zoom = 1; pick(null); };
  $("front").onclick = () => { yaw = 0; pitch = 0; zoom = 1; request(); };
  $("load").onsubmit = e => {
    e.preventDefault();
    try { use($("bench").value, "custom"); menu.value = "custom"; link(null); } catch (x) { $("error").textContent = x.message; }
  };
  $("file").onchange = async e => { const f = e.target.files[0]; if (f) { $("bench").value = await f.text(); $("load").requestSubmit(); } };
  $("waves").addEventListener("pointerdown", e => {
    const track = e.target.closest(".track");
    if (!track || e.target.closest(".bit")) return;
    const r = track.getBoundingClientRect(); go(Math.floor((e.clientX - r.left) / r.width * sim.T));
  });

  const touch = new Map(); let moved = 0, pinch = 0;
  const hit = e => {
    const r = canvas.getBoundingClientRect(); let best = null, d = 24;
    for (const [x, y, i] of spots) { const q = Math.hypot(x - e.clientX + r.left, y - e.clientY + r.top); if (q < d) { d = q; best = i; } }
    return best;
  };
  const scale = k => { zoom = Math.max(.4, Math.min(8, zoom * k)); request(); };
  canvas.onpointerdown = e => { canvas.setPointerCapture(e.pointerId); touch.set(e.pointerId, [e.clientX, e.clientY]); if (touch.size === 1) moved = 0; pinch = 0; };
  canvas.onpointermove = e => {
    const p = touch.get(e.pointerId);
    if (!p) { const i = hit(e); if (i !== near) { near = i; request(); } return; }
    const dx = e.clientX - p[0], dy = e.clientY - p[1];
    touch.set(e.pointerId, [e.clientX, e.clientY]); moved += Math.hypot(dx, dy);
    if (touch.size === 1) { yaw -= dx * .008; pitch = Math.max(-1.5, Math.min(1.5, pitch + dy * .008)); request(); }
    else { const [a, b] = [...touch.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]); if (pinch) scale(d / pinch); pinch = d; }
  };
  canvas.onpointerup = e => { const single = touch.size === 1; touch.delete(e.pointerId); if (single && moved < 5) pick(hit(e)); };
  canvas.onpointercancel = e => touch.delete(e.pointerId);
  canvas.onpointerleave = () => { if (near !== null) { near = null; request(); } };
  canvas.addEventListener("wheel", e => { e.preventDefault(); scale(Math.exp(-e.deltaY * .0015)); }, {passive: false});
  canvas.onkeydown = e => {
    const turn = {ArrowLeft: [-.12, 0], ArrowRight: [.12, 0], ArrowUp: [0, .12], ArrowDown: [0, -.12]}[e.key];
    if (turn) { yaw += turn[0]; pitch = Math.max(-1.5, Math.min(1.5, pitch + turn[1])); request(); }
    else if (e.key === "+" || e.key === "=") scale(1.15);
    else if (e.key === "-") scale(1 / 1.15);
    else if (e.key === " ") $("play").click();
    else return;
    e.preventDefault();
  };
  new ResizeObserver(() => { paintWaves(); request(); }).observe(host);
  choose(Object.hasOwn(machines, first) ? first : "adder");
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) go(2 * sim.period + 3);
  else $("play").click();
}
