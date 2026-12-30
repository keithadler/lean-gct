"""Question 2 report: the three readings of `is there a common factor'.

  strict   one phi and one G for both rules            -> see quotient.py
  local    phi a radius-1 cellwise recoding            -> swept here
  image    the eventual image (attractor) of each rule -> the positive answer

Every number quoted in TWIN-CORE.md section 2 is printed by this script.
"""
from argparse import ArgumentParser

from common import table, reflected, rev, core
from factor import delta, ends, pair, check_decomposition
from quotient import coarsest_common_factor as finest_common_factor
from minimize import canonical

SWEEP_WIDTHS = (5, 6, 7, 8, 9, 10, 11)
PAIRS = [(10, 34), (24, 46), (136, 160), (15, 170), (23, 178), (77, 232), (105, 150)]


def induced(phi, f, n):
    """The map phi induces on its image, or None if phi is not a factor map."""
    g = {}
    for x in range(1 << n):
        k, v = phi[x], phi[f[x]]
        if g.setdefault(k, v) != v:
            return None
    return g


def sparse3(x, n):
    return not any(x >> i & 1 and x >> ((i + d) % n) & 1
                   for i in range(n) for d in (1, 2))


def rotate(x, n, k):
    k %= n
    return x if not k else ((x << k) | (x >> (n - k))) & ((1 << n) - 1)


def strict(widths):
    print("strict: the finest common factor (every common factor coarsens it)")
    for n in widths:
        p = finest_common_factor(table(24, n), reflected(46, n))
        print(f"  n={n:2}  {1 << n:6} rows -> {len(set(p)):6} classes "
              f"({100 * len(set(p)) / (1 << n):.0f}% kept)")


def local():
    print("local: all 256 radius-1 cellwise recodings as candidate phi")
    f24 = {n: table(24, n) for n in SWEEP_WIDTHS}
    f46 = {n: reflected(46, n) for n in SWEEP_WIDTHS}

    def factors(fs):
        out = {}
        for r in range(256):
            gs = {}
            for n in SWEEP_WIDTHS:
                g = induced(table(r, n), fs[n], n)
                if g is None:
                    gs = None
                    break
                gs[n] = g
            if gs:
                out[r] = gs
        return out

    a, b = factors(f24), factors(f46)
    print(f"  factor maps of F24 : {len(a)}   of F46' : {len(b)}")
    both = [r for r in sorted(set(a) & set(b))
            if all(a[r][n] == b[r][n] for n in SWEEP_WIDTHS)]
    print(f"  phi factoring both with the SAME induced G: {both} "
          f"(image sizes {[len(set(table(r, 7))) for r in both]})")
    comp = []
    for r in a:
        if not 1 < len(set(table(r, 7))) < (1 << 7):
            continue
        for s in b:
            if all(canonical(index(a[r][n])) == canonical(index(b[s][n]))
                   for n in SWEEP_WIDTHS):
                comp.append((r, s))
    print(f"  compressing phi/psi with merely ISOMORPHIC induced G: {comp}")


def index(g):
    """Re-index a dict-valued map as a list, for canonical()."""
    keys = sorted(g)
    pos = {k: i for i, k in enumerate(keys)}
    return [pos[g[k]] for k in keys]


def image(widths):
    print("image: the eventual image of each rule")
    print(f"  {'n':>3} {'|core|':>7} {'core=3-sparse':>14} {'F24|core=rot+1':>15} "
          f"{'F46|core=rot-1':>15} {'pair.rev conjugates':>20}")
    for n in widths:
        check_decomposition(n)
        f, g, gr = table(24, n), table(46, n), reflected(46, n)
        c = core(f)
        print(f"  {n:>3} {len(c):>7} "
              f"{str(c == {x for x in range(1 << n) if sparse3(x, n)}):>14} "
              f"{str(all(f[x] == rotate(x, n, 1) for x in c)):>15} "
              f"{str(all(g[x] == rotate(x, n, -1) for x in core(g))):>15} "
              f"{str({pair(x, n) for x in c} == core(gr) and len({pair(x, n) for x in c}) == len(c) and all(pair(f[x], n) == gr[pair(x, n)] for x in c)):>20}")


def depth(widths):
    print("where the obstruction sits: is `pair' injective on F24^k(rows)?")
    for n in widths:
        f = table(24, n)
        g = reflected(46, n)
        live, marks = set(range(1 << n)), []
        while True:
            inj = len({pair(x, n) for x in live}) == len(live)
            marks.append('Y' if inj and all(pair(f[x], n) == g[pair(x, n)] for x in live) else '.')
            nxt = {f[x] for x in live}
            if nxt == live:
                break
            live = nxt
        print(f"  n={n:2} ({n % 4} mod 4)  k=0,1,2: {''.join(marks)}")


def genericity(widths):
    def cycles(rule, n):
        f = table(rule, n)
        c, seen, out = core(f), set(), []
        for x in sorted(c):
            if x in seen:
                continue
            k, y = 0, x
            while y not in seen:
                seen.add(y)
                y = f[y]
                k += 1
            out.append(k)
        return tuple(sorted(out))
    ref = {n: cycles(24, n) for n in widths}
    same = [r for r in range(256) if all(cycles(r, n) == ref[n] for n in widths)]
    print(f"rules with an attractor isomorphic to Rule 24's at every width "
          f"{min(widths)}-{max(widths)}: {same}")
    print("do the other twin pairs share a core at every width?")
    for a, b in PAIRS:
        row = []
        for n in widths:
            fa, fb = table(a, n), table(b, n)
            ca, cb = core(fa), core(fb)
            ia = {x: i for i, x in enumerate(sorted(ca))}
            ib = {x: i for i, x in enumerate(sorted(cb))}
            ok = canonical([ia[fa[x]] for x in sorted(ca)]) == canonical([ib[fb[x]] for x in sorted(cb)])
            row.append(('Y' if ok else '.') + str(len(ca)))
        print(f"  {a:>3}/{b:<3} " + " ".join(f"{c:>6}" for c in row))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--max-width', type=int, default=14)
    n = ap.parse_args().max_width
    strict(range(3, min(n, 14) + 1))
    print()
    local()
    print()
    image(range(3, n + 1))
    print()
    depth(range(3, n + 1))
    print()
    genericity(range(3, min(n, 12) + 1))
