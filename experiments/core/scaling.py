"""Where the other twin pairs come from.

Renumbering a ring by i -> c*i is a bijection of Z/n when gcd(c,n)=1, and it
turns a rule reading cells two apart into one reading cells one apart when
2c = 1, which needs n odd.  That is the mechanism behind the twin pairs 10/34
and 136/160 -- and it is Schaller and Svozil's scaling operator, arXiv
2512.08117, their classes C_1 and C_4, found here independently.  Rules 24 and
46 admit no such map at any width, which is the point.

Scaling spreads the neighbourhood, so the renumbering conjugates one rule to a
*rotation* of the other; the rotation turns out to leave the graph alone at
odd widths.  Both steps are printed.
"""
import argparse
import sys
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'zoo'))
from common import table
from minimize import canonical

PAIRS = [(136, 160), (10, 34), (24, 46), (15, 170), (23, 178), (77, 232), (105, 150)]


def scale(x, n, c, b):
    """H(x)_i = x_{c i + b}, a bijection of rows when gcd(c,n) = 1."""
    return sum(((x >> ((c*i + b) % n)) & 1) << i for i in range(n))


def rot(x, n, k):
    return sum(((x >> ((i + k) % n)) & 1) << i for i in range(n))


def find(a, b, n):
    """All (c, offset, k) with  H . F_a  =  R^k . F_b . H."""
    fa, fb = table(a, n), table(b, n)
    out = []
    for c in range(n):
        if gcd(c, n) != 1:
            continue
        for off in range(n):
            for k in range(n):
                if all(scale(fa[x], n, c, off) == rot(fb[scale(x, n, c, off)], n, k)
                       for x in range(1 << n)):
                    out.append((c, off, k))
    return out


def main(widths):
    print("step 1: a renumbering H(x)_i = x_{ci+b} with H.F_a = R^k.F_b.H")
    found = {}
    for a, b in PAIRS:
        row = []
        for n in widths:
            h = find(a, b, n)
            found[(a, b, n)] = h
            row.append(f"{n}:{'Y' if h else '.'}")
        print(f"  {a:>3}/{b:<3} {' '.join(row)}")
    print("\nstep 2: and that rotation leaves the graph alone")
    for a, b in PAIRS:
        row = []
        for n in widths:
            h = found[(a, b, n)]
            if not h:
                row.append(f"{n}:-")
                continue
            t = table(b, n)
            same = canonical(t) == canonical([rot(y, n, h[0][2]) for y in t])
            row.append(f"{n}:{'Y' if same else '.'}")
        print(f"  {a:>3}/{b:<3} {' '.join(row)}")
    print("\nTogether these give the graph isomorphism, at odd widths only.")
    print("24/46 has no such map at any width: its reason is the composition order.")


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-width', type=int, default=13)
    a = ap.parse_args()
    main(range(3, a.max_width + 1))
