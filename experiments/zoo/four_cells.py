"""Full graph comparison for the four-cell Rules 7739 and 14125 on small rings.

Usage: python3 experiments/zoo/four_cells.py [largest width, default 16]
Standard library only. It does not use the loop argument in four_cells.c, which
covers widths 1 through 25.

It also shows that no two of the widths 1 through 14 separate every pair of
four-cell rules that the fourteen widths separate together. Each entry of MATCH is
a pair of rules and the widths up to 14 at which their graphs agree. They differ at
the remaining widths, so no selection inside the listed widths can be enough.
"""
import sys
from itertools import combinations

from width_pairs import shape


MATCH = {(33236, 38396): set(range(1, 14)),
         (37020, 51188): set(range(1, 15)) - {10},
         (2030, 22386): {1, 2, 4, 5, 7, 8, 10, 14}}


def graph(rule, n):
    out = []
    for x in range(1 << n):
        y = 0
        for i in range(n):
            w = 0
            for d in (-1, 0, 1, 2):
                w = 2*w + (x >> (i + d) % n & 1)
            y |= (rule >> w & 1) << i
        out.append(y)
    return out


def same(r, s, n):
    names = {}
    return shape(graph(r, n), names) == shape(graph(s, n), names)


top = int(sys.argv[1]) if len(sys.argv) > 1 else 16
for n in range(1, top + 1):
    assert same(7739, 14125, n), n
print('Rules 7739 and 14125 have isomorphic graphs at widths 1 through', top)

for (r, s), widths in MATCH.items():
    assert {n for n in range(1, 15) if same(r, s, n)} == widths, (r, s)
    print('Rules', r, 'and', s, 'agree up to width 14 exactly at', sorted(widths))
for pair in combinations(range(1, 15), 2):
    assert any(set(pair) <= widths for widths in MATCH.values()), pair
print('No two of the widths 1 through 14 separate all that the fourteen separate.')
