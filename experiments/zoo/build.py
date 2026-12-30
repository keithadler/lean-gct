"""Build docs/zoo.html from exhaustive runs of every elementary rule on rings of 3 to 19 cells.

Usage: python3 experiments/zoo/build.py   (needs a C compiler; takes under two minutes)
"""
import csv
import json
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path

from properties import P
from classify import build as build_classification

here, root = Path(__file__).resolve().parent, Path(__file__).resolve().parents[2]
WIDTHS = range(3, 20)
with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp) / "zoo"
    subprocess.run(["cc", "-O2", "-o", exe, here / "zoo.c"], check=True)
    text = subprocess.run([exe, "3", "19"], check=True, capture_output=True, text=True).stdout
# rule -> width -> longest loop, the same up to rotation, transient, share on loops, share without a parent, two graph hashes
D = defaultdict(dict)
for r in csv.reader(text.splitlines()):
    D[int(r[0])][int(r[1])] = (int(r[2]), int(r[3]), int(r[4]), float(r[5]), float(r[6]), r[7], r[8])


def mirror(R): return sum((R >> p & 1) << ((p & 1) << 2 | p & 2 | p >> 2) for p in range(8))
def negative(R): return sum((1 - (R >> (7 - p) & 1)) << p for p in range(8))


species = {R: min(R, mirror(R), negative(R), mirror(negative(R))) for R in range(256)}
reps = sorted(set(species.values()))
assert len(reps) == 88
assert all(D[R][n][5:] == D[species[R]][n][5:] for R in D for n in WIDTHS)


def twins(column, widths):
    groups = defaultdict(list)
    for R in reps:
        groups[tuple(D[R][n][column] for n in widths)].append(R)
    return [g for g in groups.values() if len(g) > 1]


odd, even = [n for n in WIDTHS if n % 2], [n for n in WIDTHS if n % 2 == 0]
EXACT, ROTATED = 5, 6
assert twins(EXACT, WIDTHS) == []
assert [n for n in WIDTHS if D[105][n][EXACT] == D[150][n][EXACT]] == [4, 8, 12, 16]
assert twins(EXACT, odd) == [[10, 34], [24, 46], [136, 160]]
assert twins(EXACT, even) == [[15, 170], [23, 178], [77, 232]]
assert twins(ROTATED, WIDTHS) == [[12, 34], [15, 51], [170, 204]]
assert twins(ROTATED, odd) == [[3, 5], [10, 12, 34], [15, 51], [24, 46], [60, 90], [136, 160], [170, 204]]
assert all(D[24][n][EXACT] != D[46][n][EXACT] for n in even)


def table(R, n):
    M, out = (1 << n) - 1, []
    for x in range(1 << n):
        l, r, v = (x << 1 | x >> n - 1) & M, (x >> 1 | x << n - 1) & M, 0
        for p in range(8):
            if R >> p & 1:
                v |= (l if p & 4 else ~l) & (x if p & 2 else ~x) & (r if p & 1 else ~r)
        out.append(v & M)
    return out


def loops(F):
    seen, out = [0] * len(F), []
    for a in range(len(F)):
        x, path = a, []
        while not seen[x]:
            seen[x] = a + 1
            path.append(x)
            x = F[x]
        if seen[x] == a + 1:
            out.append(path[path.index(x):])
    return out


hearts = defaultdict(list)
for R in reps:
    hearts[tuple(tuple(sorted(map(len, loops(table(R, n))))) for n in range(3, 12))].append(R)
rotate = lambda x, k: (x << k | x >> 16 - k) & 65535


def others(R, groups): return [x for g in groups if R in g for x in g if x != R]


animals = []
for R in reps:
    F, d = table(R, 16), D[R]
    # Show the longest loop. Among equals, prefer a row that is close to half full.
    best = max(loops(F), key=lambda c: (len(c), -abs(bin(c[0]).count("1") - 8)))
    assert len(best) == d[16][0]
    lap, short = max(d[n][1] for n in range(8, 17)), max(d[n][0] for n in range(8, 17)) <= 3
    animals.append(dict(
        P[R], r=R, h="crystal" if R in (60, 90, 105, 150) else "wild" if lap > 3 else "still" if short else "walker",
        L=[d[n][0] for n in range(5, 20)], lap=d[16][1], age=d[16][2], orphan=round(d[16][4], 3),
        flip=round(sum(bin(x ^ F[x]).count("1") for x in best) / (16 * len(best)), 3), seed=best[0],
        kin=[k for k in range(256) if species[k] == R and k != R], odd=others(R, twins(EXACT, odd)), even=others(R, twins(EXACT, even)),
        wtwin=others(R, twins(ROTATED, WIDTHS)), owalk=others(R, [[3, 5], [60, 90]]),
        four=others(R, [[105, 150]]), heart=others(R, [g for g in hearts.values() if len(g) > 1])))
page = (here / "template.html").read_text(encoding="utf-8").replace("/*RING3D*/", (here / "ring3d.js").read_text(encoding="utf-8")).replace("/*DATA*/", json.dumps(animals, separators=(",", ":")))
(root / "docs/zoo.html").write_text(page, encoding="utf-8")
build_classification()
print("Wrote docs/zoo.html:", {h: sum(a["h"] == h for a in animals) for h in ("still", "walker", "crystal", "wild")})
