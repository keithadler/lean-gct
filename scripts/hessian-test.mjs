// Checks the exact arithmetic behind docs/hessian.html.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const html = readFileSync(new URL("../docs/hessian.html", import.meta.url), "utf8");
const core = html.slice(html.indexOf("/*CORE*/"), html.indexOf("/*END*/"));
const {permB, detB, rankB, hessian, permPoint, detPoint} =
  new Function(core + "return {permB, detB, rankB, hessian, permPoint, detPoint};")();
const naive = (M, sign) => { // sum over permutations, for comparison
  const n = M.length; let total = 0n;
  const go = (row, used, prod, s) => {
    if (row === n) { total += sign ? s * prod : prod; return; }
    for (let j = 0; j < n; j++) if (!(used >> j & 1)) {
      let inv = 0; for (let k = j + 1; k < n; k++) if (used >> k & 1) inv++;
      go(row + 1, used | 1 << j, prod * M[row][j], inv % 2 ? -s : s);
    }
  };
  go(0, 0, 1n, 1n); return total;
};
let seed = 7; const rnd = () => BigInt((seed = (seed * 1103515245 + 12345) % 2 ** 31) % 9 - 4);
for (let t = 0; t < 300; t++) {
  const n = 1 + t % 6, M = Array.from({length: n}, () => Array.from({length: n}, rnd));
  assert.equal(permB(M), naive(M, false)); assert.equal(detB(M), naive(M, true));
}
for (let n = 2; n <= 7; n++) {
  const P = permPoint(n), D = detPoint(n), hp = hessian(permB, P), hd = hessian(detB, D);
  assert.equal(permB(P), 0n); assert.equal(detB(D), 0n);
  assert.equal(rankB(hp), n * n, `permanent Hessian rank at n = ${n}`);
  assert.ok(rankB(hd) <= 2 * n, `determinant Hessian rank at n = ${n}`);
  if (n >= 3) assert.ok(new Set(hp.flat().filter(v => v !== 0n).map(String)).size <= 2);
  console.log(`n = ${n}: permanent Hessian rank ${rankB(hp)}, determinant Hessian rank ${rankB(hd)}`);
}
console.log("Hessian page checks passed.");
