"""How many of the 88 classes do Koopman spectra separate on small rings?

Usage: python3 experiments/zoo/spectra.py [largest width, default 14]
Standard library only. On a ring of n cells the Koopman operator of a rule is the
2^n by 2^n matrix of x -> F(x). Its characteristic polynomial is z^t times the
product of z^L - 1 over the loops of F, where L is the loop length and t counts the
states on no loop. So the spectrum with multiplicities and the list of loop lengths
determine each other, and this program compares loop lengths exactly.

Rules listed together have equal spectra at every width tested. This is a finite
computation. It does not show that they agree at larger widths.
"""
import sys
from collections import Counter, defaultdict

from width_pairs import graph, least


def loops(f):
    """Number of loops of each length in the graph x -> f[x]."""
    seen = [0] * len(f)              # 1 + the start of the walk that got here first
    found = Counter()
    for start in range(len(f)):
        x = start
        while not seen[x]:
            seen[x] = start + 1
            x = f[x]
        if seen[x] == start + 1:     # this walk closed a new loop at x
            y, length = f[x], 1
            while y != x:
                y, length = f[y], length + 1
            found[length] += 1
    return frozenset(found.items())


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    reps = sorted({least(r) for r in range(256)})
    assert len(reps) == 88
    spectra = {r: () for r in reps}
    for n in range(1, top + 1):
        blocks = defaultdict(list)
        for r in reps:
            spectra[r] += (loops(graph(r, n)),)
            blocks[spectra[r]].append(r)
        print(f'Widths 1 to {n}: {len(blocks)} classes', flush=True)
    print('Not separated:', [b for b in blocks.values() if len(b) > 1])
    if top == 14:
        assert len(blocks) == 77


if __name__ == '__main__':
    main()
