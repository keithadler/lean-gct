"""Test every step of SPECTRA.md on small rings.

Usage: python3 experiments/zoo/spectra_proof.py [largest width, default 12]
Standard library only. The proof in SPECTRA.md covers every width. This program
checks its two finite inputs (77 classes at widths 1 to 5, and the seven-cell
identity for Rule 36) and tests the remaining steps at the widths requested.
"""
import sys
from collections import defaultdict
from itertools import product

from spectra import loops
from width_pairs import graph, least


def out(rule, w):
    return tuple(rule >> (4*w[i] + 2*w[i+1] + w[i+2]) & 1 for i in range(len(w) - 2))


def recurrent(f):
    rows = set(range(len(f)))
    while True:
        image = {f[x] for x in rows}
        if image == rows:
            return rows
        rows = image


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    reps = sorted({least(r) for r in range(256)})
    blocks = defaultdict(list)
    for r in reps:
        blocks[tuple(loops(graph(r, n)) for n in range(1, 6))].append(r)
    assert len(blocks) == 77
    groups = [b for b in blocks.values() if len(b) > 1]
    assert groups == [[0, 8], [1, 19], [2, 24, 46], [4, 12], [18, 126], [36, 72],
                      [128, 136], [130, 152], [132, 140], [162, 168]]
    for w in product((0, 1), repeat=7):
        twice = out(36, out(36, w))
        assert out(36, twice) == twice[1:-1]

    for n in range(1, top + 1):
        full = 2**n - 1
        rows = range(2**n)
        right = lambda x: (x << 1 | x >> (n-1)) & full     # cell i takes cell i-1
        left = lambda x: (x >> 1 | x << (n-1)) & full      # cell i takes cell i+1
        no = lambda x: ~x & full
        f = {r: graph(r, n) for b in groups for r in b}
        live = {r: recurrent(f[r]) for r in f}
        lone = {x for x in rows if not x & left(x)}        # no two adjacent ones
        wide = {x for x in lone if not x & left(left(x))}  # and gaps of two or more
        ends = lambda x: x & no(left(x))                   # E
        fat = lambda x: x | right(x)                       # P

        assert all(f[8][f[8][x]] == 0 for x in rows)
        assert live[0] == live[8] == {0}

        grow = lambda x: x | left(x)
        assert all(f[1][x] == no(grow(fat(x))) for x in rows)
        assert all(f[19][x] == fat(no(grow(x))) for x in rows)

        assert all(f[2][x] & no(left(x)) == 0 for x in rows)
        assert all(ends(x) in lone for x in rows)
        assert all(f[24][x] == ends(x ^ right(x)) for x in rows)
        assert all(f[24][x] == ends(fat(x)) for x in lone)
        assert all(bin(f[24][x]).count('1') < bin(x).count('1') for x in lone - wide)
        assert live[2] == live[24] == wide
        assert all(f[2][x] == left(x) and f[24][x] == right(x) for x in wide)
        flip = lambda x: sum((x >> i & 1) << (-i % n) for i in range(n))
        assert all(flip(f[46][flip(x)]) == fat(ends(x)) for x in rows)

        for r in (4, 12, 72, 128, 132, 136, 140):
            assert all(f[r][x] & no(x) == 0 for x in rows)
        for r in (4, 12, 36, 72, 128, 132, 136, 140):
            assert all(f[r][x] == x for x in live[r])
        assert live[4] == live[12] == lone
        assert live[128] == live[136] == {0, full}
        assert live[132] == live[140] == lone | {full}
        assert live[36] == wide
        assert sorted(map(fat, wide)) == sorted(live[72])

        edge = lambda x: x ^ left(x)
        assert all(edge(f[126][x]) == f[18][edge(x)] for x in rows)
        assert all(f[126][x] == f[126][no(x)] for x in rows)
        assert {edge(x) for x in rows} == {x for x in rows if bin(x).count('1') % 2 == 0}
        assert all(bin(f[18][x]).count('1') % 2 == 0 for x in rows)

        for r in (130, 162, 168):
            assert all(f[r][x] & no(left(x)) == 0 for x in rows)
            assert all(f[r][x] == left(x) for x in live[r])
        assert live[130] == live[152] == wide | {full}
        assert all(f[152][x] == right(x) for x in live[152])
        assert all(bin(f[152][x]).count('1') <= bin(x).count('1') for x in rows)
        assert live[162] == lone | {full}
        assert live[168] == {no(x) for x in live[162]}

        for b in groups:
            assert len({loops(f[r]) for r in b}) == 1, (n, b)
    print('Widths 1 to 5 give 77 classes, and the seven-cell identity holds.')
    print('Every other step of SPECTRA.md holds at widths 1 to', top)


if __name__ == '__main__':
    main()
