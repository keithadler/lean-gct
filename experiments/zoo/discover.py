"""Classify complete finite state graphs exactly, using only the standard library.

Run from any directory. Default report covers all 256 rules at widths 3..16.
Use --pair 105 150 to include the first failing width and a concrete invariant.
"""
import argparse
import csv
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from conjugacy import step


def rotation(word):
    """Lexicographically least cyclic rotation, preserving direction."""
    n = len(word)
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = word[(i+k) % n], word[(j+k) % n]
        if a == b:
            k += 1
            continue
        if a > b:
            i += k + 1
            if i == j:
                i += 1
        else:
            j += k + 1
            if i == j:
                j += 1
        k = 0
    i = min(i, j)
    return tuple(word[i:] + word[:i])


def shape(edges, types):
    """Compare signatures only with the same tree dictionary at one width.

    Dictionaries resolve collisions by full tuple equality. Peel trees from
    the outside in, then read each directed cycle as a word of tree types.
    """
    degree = [0] * len(edges)
    children = [[] for _ in edges]
    for y in edges:
        degree[y] += 1

    def tree(x):
        key = tuple(sorted(children[x]))
        return types.setdefault(key, len(types))

    queue = [i for i, d in enumerate(degree) if not d]
    for x in queue:
        y = edges[x]
        children[y].append(tree(x))
        degree[y] -= 1
        if not degree[y]:
            queue.append(y)
    cycles = []
    for x in range(len(edges)):
        if degree[x]:
            word = []
            while degree[x]:
                degree[x] = 0
                word.append(tree(x))
                x = edges[x]
            cycles.append(rotation(word))
    return tuple(sorted(cycles))


def representative(r):
    mirror = sum(((r >> i) & 1) << ((i & 1)*4 + (i & 2) + (i >> 2)) for i in range(8))
    def invert(v):
        return sum((1 - (v >> (7-i) & 1)) << i for i in range(8))
    return min(r, mirror, invert(r), invert(mirror))


def profile(edges):
    """Multiset of parent counts at fixed points, including self-loops."""
    degree = [0] * len(edges)
    for y in edges:
        degree[y] += 1
    return sorted(degree[i] for i, y in enumerate(edges) if i == y)


def scan(widths):
    matches = defaultdict(list)
    reps = [representative(r) for r in range(256)]
    assert len(set(reps)) == 88
    for n in widths:
        types, classes = {}, defaultdict(list)
        for r in range(256):
            edges = [step(r, x, n) for x in range(1 << n)]
            classes[shape(edges, types)].append(r)
        for group in classes.values():
            assert all(reps[r] in group for r in group)
            for pair in combinations(sorted({reps[r] for r in group}), 2):
                matches[pair].append(n)
        print(f'{n:2} cells: {len(classes)} distinct state graphs')
    return matches


def compare(a, b, widths):
    failed = False
    for n in widths:
        types = {}
        x, y = [[step(r, v, n) for v in range(1 << n)] for r in (a, b)]
        same = shape(x, types) == shape(y, types)
        print(n, 'match' if same else 'different')
        if not same and not failed:
            failed = True
            u, v = profile(x), profile(y)
            if u != v:
                print('Fixed-point counts:', len(u), len(v))
                if len(u) == len(v):
                    print('First differing parent counts in sorted order:',
                          next((i, j) for i, j in zip(u, v) if i != j))
            else:
                print('Distinct directed cycle words with attached trees.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-width', type=int, default=16)
    ap.add_argument('--pair', type=int, nargs=2, metavar=('A', 'B'))
    ap.add_argument('--output', type=Path, default=Path(__file__).with_name('matches.csv'))
    args = ap.parse_args()
    if args.max_width < 3 or any(not 0 <= r <= 255 for r in args.pair or []):
        ap.error('Use widths ≥ 3 and rules 0..255')
    widths = range(3, args.max_width + 1)
    if args.pair:
        compare(*args.pair, widths)
    else:
        matches = scan(widths)
        with args.output.open('w', newline='') as out:
            writer = csv.writer(out, lineterminator='\n')
            writer.writerow(['rule_a', 'rule_b', *widths])
            for (a, b), ns in sorted(matches.items()):
                writer.writerow([a, b, *(int(n in ns) for n in widths)])
