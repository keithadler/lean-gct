"""Which pairs of ring sizes separate all 88 classes?

Usage: python3 experiments/zoo/width_pairs.py [largest width, default 12]
Standard library only. Graphs are compared exactly: rooted trees get integer
names from one shared table per width, so no hashing or sampling is involved.
This tests finitely many widths. It proves nothing about larger ones.
"""
import sys
from collections import defaultdict
from itertools import combinations


def least(rule):
    """Smallest rule number under reflection and exchange of symbols."""
    out = []
    for reverse in (0, 1):
        for swap in (0, 1):
            total = 0
            for i in range(8):
                j = (i & 1) << 2 | i & 2 | i >> 2 if reverse else i
                total |= ((rule >> (j ^ 7 * swap) & 1) ^ swap) << i
            out.append(total)
    return min(out)


def graph(rule, n):
    full = (1 << n) - 1
    out = []
    for x in range(1 << n):
        left = (x << 1 | x >> (n - 1)) & full     # bit i holds cell i-1
        right = (x >> 1 | x << (n - 1)) & full    # bit i holds cell i+1
        y = 0
        for k in range(8):
            if rule >> k & 1:
                y |= ((left if k & 4 else ~left) & (x if k & 2 else ~x)
                      & (right if k & 1 else ~right))
        out.append(y & full)
    return out


def shape(f, names):
    """Complete isomorphism invariant of the directed graph x -> f[x]."""
    waiting = [0] * len(f)
    for y in f:
        waiting[y] += 1
    children = [[] for _ in f]

    def name(x):
        return names.setdefault(tuple(sorted(children[x])), len(names))

    leaves = [x for x, d in enumerate(waiting) if d == 0]
    seen = bytearray(len(f))
    while leaves:
        x = leaves.pop()
        seen[x] = 1
        y = f[x]
        children[y].append(name(x))
        waiting[y] -= 1
        if waiting[y] == 0:
            leaves.append(y)
    cycles = defaultdict(int)                     # only cycle vertices remain
    for x in range(len(f)):
        if not seen[x]:
            word = []
            while not seen[x]:
                seen[x] = 1
                word.append(name(x))
                x = f[x]
            cycles[rotation(word)] += 1
    return frozenset(cycles.items())


def rotation(w):
    """Least cyclic rotation, in linear time."""
    n, i, j, k = len(w), 0, 1, 0
    while i < n and j < n and k < n:
        a, b = w[(i + k) % n], w[(j + k) % n]
        if a == b:
            k += 1
            continue
        if a > b:
            i += k + 1
        else:
            j += k + 1
        j += i == j
        k = 0
    s = min(i, j)
    return tuple(w[s:] + w[:s])


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    reps = sorted({least(r) for r in range(256)})
    assert len(reps) == 88
    label = {}
    for n in range(1, top + 1):
        names = {}
        label[n] = {r: shape(graph(r, n), names) for r in reps}
        blocks = defaultdict(list)
        for r in reps:
            blocks[label[n][r]].append(r)
        merged = [b for b in blocks.values() if len(b) > 1]
        print(f'Width {n}: {len(blocks)} classes', merged if n > 3 else '', flush=True)
    bad = []
    for a, b in combinations(range(1, top + 1), 2):
        if (a + b) % 2:
            classes = len({(label[a][r], label[b][r]) for r in reps})
            if classes < 88:
                bad.append(((a, b), classes))
    print('Odd/even pairs tested:', (top // 2) * ((top + 1) // 2))
    print('Pairs that fail, with their class counts:', bad)


if __name__ == '__main__':
    main()
