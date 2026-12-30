"""Local semiconjugacies between elementary rules.

For every radius-1 cellwise recoding phi (all 256 of them, used as a spatial
map, not as a dynamics) and every pair of rules a, b, test phi . F_a = F_b . phi
on every row at several widths.  This is the check missing from the first pass
at question 2: a factor map of F_a was found, but whether the induced dynamics
was itself an elementary rule was never asked.
"""
from functools import lru_cache

from common import table as _table

table = lru_cache(maxsize=None)(lambda rule, n: tuple(_table(rule, n)))

WIDTHS = (3, 4, 5, 6, 7, 8, 9, 10, 11)


def semiconjugacies(a, widths=WIDTHS):
    """All (phi, b) with phi . F_a = F_b . phi, and the image size of phi.

    For a fixed phi the required values of F_b are forced on image(phi), so the
    candidate rules are read off instead of searched: build the constraint
    y -> t once per width and test the 256 rules against it.
    """
    out = []
    for p in range(256):
        cand, sizes = set(range(256)), []
        for n in widths:
            fa, fp = table(a, n), table(p, n)
            need = {}
            bad = False
            for x in range(1 << n):
                y, t = fp[x], fp[fa[x]]
                if need.setdefault(y, t) != t:
                    bad = True
                    break
            if bad:
                cand = set()
                break
            sizes.append(len(need))
            cand &= {b for b in cand
                     if all(table(b, n)[y] == t for y, t in need.items())}
            if not cand:
                break
        for b in sorted(cand):
            out.append((p, b, sizes))
    return out


def describe(p):
    """Name a radius-1 recoding, bit j of the window index = cell i+j-1."""
    names = {
        0: 'constant 0', 255: 'constant 1',
        204: 'identity', 51: 'complement',
        240: 'shift left', 15: 'shift left, complemented',
        170: 'shift right', 85: 'shift right, complemented',
        102: 'x_i xor x_{i+1}  (run boundary, delta)',
        60: 'x_{i-1} xor x_i  (run boundary, delta)',
        153: 'not (x_i xor x_{i+1})', 195: 'not (x_{i-1} xor x_i)',
    }
    return names.get(p, f'rule {p} as a recoding')


def pinned(a, widths=WIDTHS):
    """Only the semiconjugacies whose target rule is uniquely determined.

    A phi with a small image satisfies the identity for many rules at once,
    which says nothing; requiring a single candidate b removes that noise.
    """
    from collections import defaultdict
    by_phi = defaultdict(list)
    for p, b, sizes in semiconjugacies(a, widths):
        by_phi[p].append((b, sizes))
    return {p: v[0] for p, v in by_phi.items() if len(v) == 1}


def main():
    from common import step, rev
    from factor import delta, ends

    def f46r(x, n):
        return rev(step(46, rev(x, n), n), n)

    print("The two rules are the two composition orders of one pair of local maps.")
    print("  delta(x)_i = x_{i-1} xor x_i      ends(x)_i = x_i and not x_{i+1}")
    for n in range(3, 19):
        for x in range(1 << n):
            assert step(24, x, n) == ends(delta(x, n), n)
            assert f46r(x, n) == delta(ends(x, n), n)
            assert delta(step(24, x, n), n) == f46r(delta(x, n), n)
            assert ends(f46r(x, n), n) == step(24, ends(x, n), n)
    print("  F24 = ends . delta        F46' = delta . ends        (every row, widths 3-18)")
    print("  delta . F24 = F46' . delta        ends . F46' = F24 . ends")
    print()
    print("Radius-1 recodings whose target rule is pinned (unique b), widths 3-11:")
    for a in (24, 46, 2):
        print(f"  F{a}:")
        for p, (b, sizes) in sorted(pinned(a).items()):
            if p in (0, 255) or b in (0, 255):
                continue
            print(f"    phi = {describe(p):42} -> Rule {b:3}"
                  f"   (image {sizes[-1]} of {1 << WIDTHS[-1]} rows)")


if __name__ == '__main__':
    main()
