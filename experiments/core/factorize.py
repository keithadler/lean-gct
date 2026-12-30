"""Which elementary rules factor as a composition of two radius-1 local maps?

Rule 24 = ends . delta and the reflected Rule 46 = delta . ends, so the twin is
an instance of writing one system as u.v and the other as v.u.  This asks how
common that is: enumerate all 256*256 ordered pairs of radius-1 cellwise maps,
keep the pairs whose composite is itself an elementary rule, and then look for
twin pairs (a, b) with a = u.v and b = v.u up to the reflection/complement
symmetries.
"""
from collections import defaultdict
from itertools import product

from common import table, rev

WIDTHS = (5, 6, 7, 8, 9, 10, 11)
SYMMETRY_WIDTHS = (3, 4, 5, 6, 7, 8, 9, 10, 11)


def compose(u, v, n):
    """u . v as a map on rows of n cells."""
    tu, tv = table(u, n), table(v, n)
    return [tu[tv[x]] for x in range(1 << n)]


def factorisations():
    """rule -> set of (u, v) with F_rule = u . v at every width in WIDTHS."""
    out = defaultdict(set)
    ref = {(r, n): table(r, n) for r in range(256) for n in WIDTHS}
    for u, v in product(range(256), repeat=2):
        b = None
        for n in WIDTHS:
            c = compose(u, v, n)
            cand = [r for r in range(256) if ref[(r, n)] == c] if b is None else \
                   ([b] if ref[(b, n)] == c else [])
            if not cand:
                b = None
                break
            b = cand[0]
        if b is not None:
            out[b].add((u, v))
    return out


def variants(r):
    """The rule's reflection/complement family, as rules."""
    mirror = sum(((r >> i) & 1) << ((i & 1) * 4 + (i & 2) + (i >> 2)) for i in range(8))

    def inv(v):
        return sum((1 - (v >> (7 - i) & 1)) << i for i in range(8))
    return {r, mirror, inv(r), inv(mirror)}


if __name__ == '__main__':
    fac = factorisations()
    print(f"{sum(len(v) for v in fac.values())} ordered pairs (u, v) of radius-1 maps "
          f"have an elementary composite; {len(fac)} rules are hit.")
    print()
    pairs = [(10, 34), (24, 46), (136, 160), (15, 170), (23, 178), (77, 232), (105, 150)]
    print("twin pairs (a, b) with a = u.v and some member of b's family = v.u:")
    for a, b in pairs:
        hits = set()
        for u, v in fac.get(a, ()):
            for c in fac:
                if (v, u) in fac[c] and c in variants(b):
                    hits.add((u, v, c))
        if hits:
            for u, v, c in sorted(hits):
                print(f"  {a:>3}/{b:<3}:  F{a} = u.v and F{c} = v.u   with u = rule {u}, v = rule {v}")
        else:
            print(f"  {a:>3}/{b:<3}:  none")
