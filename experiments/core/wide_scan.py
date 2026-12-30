"""Question 4: extend the exhaustive twin search past width 16.

Rules in the same reflection/complement class always have isomorphic ring
graphs, so only the 88 class representatives need to be enumerated; this is the
only change from experiments/zoo/discover.py, whose `shape` signature (exact:
equal signatures iff isomorphic graphs) is reused unchanged.
"""
import sys
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'zoo'))
from discover import shape, representative, step


def images(rule, n):
    mask = (1 << n) - 1
    terms = [p for p in range(8) if rule >> p & 1]
    out = []
    for x in range(1 << n):
        left = (x << 1 | x >> (n - 1)) & mask
        right = x >> 1 | (x & 1) << (n - 1)
        y = 0
        for p in terms:
            y |= (left if p & 4 else ~left) & (x if p & 2 else ~x) & (right if p & 1 else ~right)
        out.append(y & mask)
    return out


def scan(widths, reps=None):
    reps = reps or sorted({representative(r) for r in range(256)})
    matches = defaultdict(list)
    for n in widths:
        types, classes = {}, defaultdict(list)
        for r in reps:
            classes[shape(images(r, n), types)].append(r)
        for group in classes.values():
            for pair in combinations(sorted(group), 2):
                matches[pair].append(n)
        print(f'{n:2} cells: {len(classes)} distinct state graphs among {len(reps)} classes',
              flush=True)
    return matches


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--widths', type=int, nargs='+', required=True)
    a = ap.parse_args()
    m = scan(a.widths)
    for pair, ns in sorted(m.items()):
        print(f'  {pair[0]:>3}/{pair[1]:<3} matches at {ns}', flush=True)
