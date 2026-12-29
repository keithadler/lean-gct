"""One odd and one even ring always suffice, apart from {1,2}, {2,3} and {1,4}.

Usage: pip install python-flint; python3 experiments/zoo/all_widths.py
Computer-assisted proof for every width. It is outside Lean. Steps:

1. Counts such as fixed points and collisions on a ring of n cells equal
   trace(M^n) for a fixed 0-1 matrix M, for every n >= 1. So the difference of
   one count between two rules is a sum of m*z^n over eigenvalues z.
2. For n of one parity, if one real eigenvalue strictly dominates, that sum is
   nonzero from an explicit n on. Arb's certified root enclosures decide this.
3. Widths below START are settled by comparing the full graphs exactly.
4. The five pairs left open in both parities have short proofs, see HAND.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from flint import arb, ctx, fmpz_mat, fmpz_poly

from width_pairs import graph, least, shape

ctx.prec = 200
START = 17                       # graphs are compared directly below this width


def out(rule, w):
    return tuple(rule >> (4*w[i] + 2*w[i+1] + w[i+2]) & 1 for i in range(len(w) - 2))


def power(rule, w, k):
    for _ in range(k):
        w = out(rule, w)
    return w


# A count is a window length, a number of simultaneous rows, and a local test.
def fixed(k):                    # F^k(x) = x
    return 2*k + 1, 1, lambda r, w: power(r, w[0], k)[0] == w[0][k]


def settled(j, k):               # F^j(x) = F^k(x), j > k
    return 2*j + 1, 1, lambda r, w: (power(r, w[0], j)[0]
                                     == power(r, w[0][j-k:j+k+1], k)[0])


def collide(rows, k=1):          # tuples of rows with one common image under F^k
    return 2*k + 1, rows, lambda r, w: len({power(r, t, k) for t in w}) == 1


COUNTS = {'Fix F': fixed(1), 'Fix F^2': fixed(2), 'Col F': collide(2),
          'F^2=F': settled(2, 1), 'Fix F^3': fixed(3), 'F^3=F^2': settled(3, 2),
          'F^3=F': settled(3, 1), 'Fix F^4': fixed(4), 'Triples': collide(3),
          'Col F^2': collide(2, 2)}


def spectrum(rule, count):
    """Nonzero eigenvalues, as {irreducible integer polynomial: multiplicity}."""
    length, rows, test = count
    next_ = defaultdict(set)
    for w in product(product((0, 1), repeat=length), repeat=rows):
        if test(rule, w):
            next_[tuple(t[:-1] for t in w)].add(tuple(t[1:] for t in w))
    # Vertices without a successor or predecessor lie on no closed walk.
    while True:
        heads = {v for vs in next_.values() for v in vs}
        keep = {u: {v for v in vs if v in next_} for u, vs in next_.items() if u in heads}
        keep = {u: vs for u, vs in keep.items() if vs}
        if keep == next_:
            break
        next_ = keep
    names = {v: i for i, v in enumerate(next_)}
    if not names:
        return Counter()
    m = [[0]*len(names) for _ in names]
    for u, vs in next_.items():
        for v in vs:
            m[names[u]][names[v]] = 1
    found = Counter()
    for p, mult in fmpz_mat(m).charpoly().factor()[1]:
        c = tuple(int(a) for a in p.coeffs())
        if c != (0, 1):
            found[c if c[-1] > 0 else tuple(-a for a in c)] += mult
    return found


sums = {}


def power_sum(c, n):
    """Sum of n-th powers of the roots of the monic polynomial c, exactly."""
    s = sums.setdefault(c, [len(c) - 1])
    d = len(c) - 1
    while len(s) <= n:
        k = len(s)
        s.append(-sum(c[d-i]*s[k-i] for i in range(1, min(k-1, d) + 1))
                 - (k*c[d-k] if k <= d else 0))
    return s[n]


def value(diff, n):
    return sum(m*power_sum(c, n) for c, m in diff.items())


def fold(diff, parity):
    """Rewrite roots -z as z. Exact for n of the given parity."""
    new = Counter()
    for c, m in diff.items():
        d = len(c) - 1
        flip = tuple(a*(-1)**(d-i) for i, a in enumerate(c))
        if flip == c:            # the roots come in pairs z, -z
            if parity == 0:
                new[c] += m
        elif flip < c:
            new[flip] += m if parity == 0 else -m
        else:
            new[c] += m
    return {c: m for c, m in new.items() if m}


enclosed = {}


def enclosures(c):
    if c not in enclosed:
        got = [z for z, mult in fmpz_poly(list(c)).complex_roots() for _ in range(mult)]
        assert len(got) == len(c) - 1
        enclosed[c] = got
    return enclosed[c]


def nonzero_from(diff, parity):
    """Certified N with value(diff, n) != 0 for all n >= N of this parity, or None."""
    terms = [(abs(z), z, m) for c, m in fold(diff, parity).items() for z in enclosures(c)]
    if not terms:
        return None
    lead = max(terms, key=lambda t: float(t[0].mid()))
    rest = [t for t in terms if t is not lead]
    if not lead[1].imag == 0:
        return None
    weight = abs(lead[2])
    # At even n a partner -z of the leading root adds with the same sign.
    if parity == 0:
        for t in list(rest):
            if t[1].imag == 0 and t[2] == lead[2] and (t[1].real + lead[1].real).contains(0):
                rest.remove(t)   # dropping a term of equal sign keeps the bound valid
    if not all(t[0] < lead[0] for t in rest):
        return None
    for n in range(1 if parity else 2, START + 1, 2):
        # Each ratio is below 1, so the inequality persists for larger n.
        if sum((abs(t[2])*(t[0]/lead[0])**n for t in rest), arb(0)) < weight:
            return n
    return None


# Pairs open in both parities, with a parity at which F_r, F_s always differ.
# 105 fixes 4 rows if 4|n, else 0. 105 and 150 have fibres of size 1, or 4 if 3|n.
#  15, 105 even: 15 fixes 2 rows, against 0 or 4.
#  45, 150 even: 150 fixes 4 rows. 45 fixes 3 if 3|n, else 0.
#  45, 105 even: if 4|n compare 4 with 0 or 3. If n = 2 mod 4 and 3|n compare 0
#     with 3. Otherwise 105 is a bijection, while 45 sends both the zero row and
#     the alternating row to the all-one row.
#  90 odd: every nonempty fibre has size 2, against 1 or 4 for 105 and 150.
HAND = {(15, 105): 0, (45, 105): 0, (45, 150): 0, (90, 105): 1, (90, 150): 1}


def check_hand(top):
    for n in range(1, top + 1):
        g = {r: graph(r, n) for r in (15, 45, 90, 105, 150)}
        fix = {r: sum(x == y for x, y in enumerate(f)) for r, f in g.items()}
        fibres = {r: set(Counter(f).values()) for r, f in g.items()}
        assert fix[105] == (4 if n % 4 == 0 else 0) and fix[45] == (3 if n % 3 == 0 else 0)
        assert fibres[105] == fibres[150] == ({4} if n % 3 == 0 else {1})
        if n % 2:
            assert fibres[90] == {2}
        else:
            assert fix[15] == 2 and fix[150] == 4
            alternating = sum(1 << i for i in range(0, n, 2))
            assert g[45][0] == g[45][alternating] == 2**n - 1


def main():
    reps = sorted({least(r) for r in range(256)})
    pairs = list(combinations(reps, 2))
    assert len(reps) == 88
    spec = {k: {r: spectrum(r, c) for r in reps} for k, c in COUNTS.items()}

    # The traces must reproduce direct counts.
    for n in range(1, 9):
        for r in reps:
            f = graph(r, n)
            size = Counter(f).values()
            direct = {'Fix F': sum(f[x] == x for x in range(2**n)),
                      'Fix F^2': sum(f[f[x]] == x for x in range(2**n)),
                      'Fix F^3': sum(f[f[f[x]]] == x for x in range(2**n)),
                      'Fix F^4': sum(f[f[f[f[x]]]] == x for x in range(2**n)),
                      'F^2=F': sum(f[f[x]] == f[x] for x in range(2**n)),
                      'F^3=F^2': sum(f[f[f[x]]] == f[f[x]] for x in range(2**n)),
                      'F^3=F': sum(f[f[f[x]]] == f[x] for x in range(2**n)),
                      'Col F': sum(v**2 for v in size), 'Triples': sum(v**3 for v in size),
                      'Col F^2': sum(v**2 for v in Counter(f[y] for y in f).values())}
            for k in COUNTS:
                assert value(spec[k][r], n) == direct[k], (k, r, n)
    print('Trace formulas agree with direct counts for 88 rules, widths 1 to 8.')

    memo, open_, used = {}, {0: [], 1: []}, Counter()
    for r, s in pairs:
        for parity in (0, 1):
            for k in COUNTS:
                a, b = spec[k][r], spec[k][s]
                diff = {c: a[c] - b[c] for c in set(a) | set(b) if a[c] != b[c]}
                key = tuple(sorted(diff.items())), parity
                if key not in memo:
                    memo[key] = nonzero_from(diff, parity) if diff else None
                if memo[key] is not None:
                    n = memo[key]            # exact integer spot check
                    assert all(value(diff, i) for i in range(n, 200, 2))
                    used[k] += 1
                    break
            else:
                open_[parity].append((r, s))
    print('Separated at every width from', START, 'on:', dict(used))
    print('Open at even widths:', open_[0])
    print('Open at odd widths:', open_[1])
    assert set(open_[0]) & set(open_[1]) == set(HAND)
    check_hand(12)
    print('Open in both parities, settled by hand:', sorted(HAND))

    same = defaultdict(set)                  # pair -> widths below START where graphs agree
    for n in range(1, START):
        names = {}
        lab = {r: shape(graph(r, n), names) for r in reps}
        for p in pairs:
            if lab[p[0]] == lab[p[1]]:
                same[p].add(n)
    failing = set()
    for p in pairs:
        for parity in (0, 1):
            here = [n for n in same[p] if n % 2 == parity]
            other = [n for n in same[p] if n % 2 != parity]
            failing |= {tuple(sorted((a, b))) for a in here for b in other}
            # A pair that may agree at large widths of one parity must never agree
            # at the other parity, or an infinite family could fail.
            if p in open_[parity] and HAND.get(p) != parity:
                assert not other, (p, other)
    print('Odd/even pairs that fail, among all widths:', sorted(failing))
    assert failing == {(1, 2), (2, 3), (1, 4)}


if __name__ == '__main__':
    main()
