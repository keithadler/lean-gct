"""Run the 24/46 mechanism forwards: which pairs does it generate?

Rule 24 is E.D and reflected Rule 46 is D.E, one pair of radius-one maps in the
two orders.  Rather than check that against the twin pairs we already know --
factorize.py does that -- take every ordered pair (u, v) of elementary maps
whose composites are themselves elementary, form a = u.v and b = v.u, and ask
which of those pairs have isomorphic ring graphs.

Composites are compared up to the symmetry class of b, since 24/46 needs a
reflection.
"""
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'zoo'))
from common import table
from minimize import canonical
from discover import representative


def gate(r, a, b, c):
    return (r >> ((a << 2) | (b << 1) | c)) & 1


def composite(u, v):
    """Rule number of u.v if it is elementary, else None.

    (u.v)(x)_i reads x_{i-2..i+2}; it is elementary when the answer depends on
    the middle three cells alone.
    """
    out = {}
    for w in range(32):
        bits = [(w >> k) & 1 for k in range(5)][::-1]      # x_{i-2} .. x_{i+2}
        mid = [gate(v, bits[j], bits[j+1], bits[j+2]) for j in range(3)]
        val = gate(u, mid[0], mid[1], mid[2])
        key = (bits[1], bits[2], bits[3])
        if out.setdefault(key, val) != val:
            return None
    return sum(out[((k >> 2) & 1, (k >> 1) & 1, k & 1)] << k for k in range(8))


def family(r):
    return [s for s in range(256) if representative(s) == representative(r)]


def main():
    pairs = defaultdict(list)
    elem = 0
    for u in range(256):
        for v in range(256):
            a, b = composite(u, v), composite(v, u)
            if a is None or b is None:
                continue
            elem += 1
            ra, rb = representative(a), representative(b)
            if ra != rb:
                pairs[tuple(sorted((ra, rb)))].append((u, v))
    print(f"{elem} ordered pairs (u,v) with both composites elementary")
    print(f"{len(pairs)} distinct class pairs {{u.v, v.u}} with the two sides different\n")

    widths = [3, 4, 5, 6, 7, 8, 9]
    print("class pair   isomorphic at width 3..9 (odd/even)      example (u,v)")
    hits = []
    for (ra, rb), wit in sorted(pairs.items()):
        row = []
        for n in widths:
            ta = table(ra, n)
            ok = any(canonical(ta) == canonical(table(s, n)) for s in family(rb))
            row.append('Y' if ok else '.')
        if any(c == 'Y' for c in row):
            hits.append(((ra, rb), row, wit[0]))
            print(f"  {ra:>3}/{rb:<3}    {' '.join(f'{n}:{c}' for n, c in zip(widths, row))}"
                  f"      u={wit[0][0]}, v={wit[0][1]}")
    if not hits:
        print("  (none)")
    print(f"\n{len(hits)} of {len(pairs)} class pairs are isomorphic at some width.")
    allodd = [h for h in hits if all(h[1][i] == 'Y' for i, n in enumerate(widths) if n % 2)]
    print("isomorphic at EVERY odd width tested:",
          ", ".join(f"{a}/{b}" for (a, b), _, _ in allodd) or "none")


if __name__ == '__main__':
    main()
