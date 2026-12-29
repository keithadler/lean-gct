"""Full graph comparison for the four-cell Rules 7739 and 14125 on small rings.

Usage: python3 experiments/zoo/four_cells.py [largest width, default 16]
Standard library only. It does not use the loop argument in four_cells.c, which
covers widths 1 through 25.
"""
import sys

from width_pairs import shape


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


top = int(sys.argv[1]) if len(sys.argv) > 1 else 16
for n in range(1, top + 1):
    names = {}
    assert shape(graph(7739, n), names) == shape(graph(14125, n), names), n
print('Rules 7739 and 14125 have isomorphic graphs at widths 1 through', top)
