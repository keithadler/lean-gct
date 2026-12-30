"""Question 2: is there a common factor system under Rules 24 and 46?

Rule 24 is  ends . delta  and (in reflected coordinates) Rule 46 is  pair . ends,
where delta x_i = x_{i-1} xor x_i, ends x_i = x_i and not x_{i+1},
pair x_i = x_i or x_{i-1}.  Both are therefore built out of the same
marker vocabulary.  This script tests the consequences exhaustively.
"""
import sys
from argparse import ArgumentParser
from common import step, rev, table, reflected, core


def delta(x, n):
    return (x ^ (x << 1) ^ (x >> (n - 1))) & ((1 << n) - 1)


def ends(x, n):
    """x_i and not x_{i+1}: the right-hand end of each run of ones."""
    mask = (1 << n) - 1
    right = x >> 1 | (x & 1) << (n - 1)
    return x & ~right & mask


def pair(x, n):
    mask = (1 << n) - 1
    return (x | (x << 1) | (x >> (n - 1))) & mask


def check_decomposition(n):
    """rule24 = ends.delta and rev.rule46.rev = pair.ends, on every row."""
    for x in range(1 << n):
        assert step(24, x, n) == ends(delta(x, n), n), (n, x)
        assert rev(step(46, rev(x, n), n), n) == pair(ends(x, n), n), (n, x)


def orbit_core(f):
    return core(f)


def report(n):
    check_decomposition(n)
    f24 = table(24, n)
    f46 = reflected(46, n)          # rev . F46 . rev
    c24, c46 = orbit_core(f24), orbit_core(f46)
    # pair as a candidate isomorphism of the two cores
    img = {x: pair(x, n) for x in c24}
    inj = len(set(img.values())) == len(c24)
    onto = set(img.values()) == c46
    comm = inj and onto and all(img[f24[x]] == f46[img[x]] for x in c24)
    # delta as a candidate common factor map
    d24 = {}
    ok24 = True
    for x in range(1 << n):
        k, v = delta(x, n), delta(f24[x], n)
        if d24.setdefault(k, v) != v:
            ok24 = False
    d46 = {}
    ok46 = True
    for x in range(1 << n):
        k, v = delta(x, n), delta(f46[x], n)
        if d46.setdefault(k, v) != v:
            ok46 = False
    same = ok24 and ok46 and d24 == d46
    return dict(n=n, c24=len(c24), c46=len(c46), pair_inj=inj,
                pair_onto=onto, pair_conj=comm,
                delta_factor_24=ok24, delta_factor_46=ok46, delta_same=same)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--max-width', type=int, default=18)
    a = p.parse_args()
    print(f"{'n':>3} {'|core24|':>8} {'|core46|':>8} {'pair:inj':>9} "
          f"{'onto':>5} {'conj':>5} | {'delta factors 24':>16} {'46':>4} {'same G':>7}")
    for n in range(3, a.max_width + 1):
        r = report(n)
        print(f"{r['n']:>3} {r['c24']:>8} {r['c46']:>8} {str(r['pair_inj']):>9} "
              f"{str(r['pair_onto']):>5} {str(r['pair_conj']):>5} | "
              f"{str(r['delta_factor_24']):>16} {str(r['delta_factor_46']):>4} {str(r['delta_same']):>7}")
