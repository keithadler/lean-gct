"""Write the certificates that Lean checks for Theorem 6.

Usage: python3 experiments/zoo/width_certificates.py   (about 10 seconds, standard library only)
Writes LeanGCT/Widths/*.lean. Nothing here is trusted: Lean rechecks every number.

A count is the trace of a power of a 0-1 matrix. Each record holds its first values,
a lower growth bound (closed walks at one vertex), an upper growth bound (an integer
weight) and a modulus for which the matrix powers repeat. See LeanGCT/Certificate.lean, and
LeanGCT/Machine.lean for the pairs that separate slowly.
"""
import sys
from math import gcd
from multiprocessing import Pool
from pathlib import Path

from width_pairs import least

N, C = 24, 12
OUT = Path(__file__).resolve().parents[2] / 'LeanGCT' / 'Widths'
REPS = sorted({least(r) for r in range(256)})
# (rows, iterate j, iterate k); rows = 1 means F^j = F^k, otherwise a common k-th iterate
KINDS = [(1, 1, 0), (1, 2, 0), (1, 2, 1), (2, 1, 1), (1, 3, 0), (1, 3, 2), (1, 3, 1)]
SLOW = [((2, 1, 1), 780), ((3, 1, 1), 288), ((2, 2, 2), 360)]
GAPS = [(3, 1, 1), (2, 2, 2), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 5, 0), (1, 5, 3), (1, 6, 0), (1, 6, 1)]


def lean_kind(c):
    rows, j, k = c
    return f'.agree {j} {k}' if rows == 1 else f'.coll {rows-1} {k}'


def back(r, u):
    return [r >> (4*u[i+2] + 2*u[i+1] + u[i]) & 1 for i in range(len(u) - 2)]


def after(r, u, k):
    for _ in range(k):
        u = back(r, u)
    return u


def rows_of(r, c):
    """Successor lists of every vertex, as in Kind.test and Walk.mul."""
    q, j, k = c
    top = max(j, k)
    A, length = 2**q, 2*top + 1
    K = A**(length - 1)
    good = []
    for w in range(A*K):
        lines = [[w >> (q*i + t) & 1 for i in range(length)] for t in range(q)]
        if q == 1:
            good.append(after(r, lines[0], j)[top-j] == after(r, lines[0], k)[top-k])
        else:
            good.append(len({after(r, x, k)[0] for x in lines}) == 1)
    return [[(A*u + a) % K for a in range(A) if good[A*u + a]] for u in range(K)]


def apply(M, x):
    return [sum(map(x.__getitem__, row)) for row in M]


def packed(M, q, top):
    """Lists of packed columns for powers 0..top, with the field width."""
    b = q*top + 1
    x, out = [1 << b*u for u in range(len(M))], []
    for _ in range(top + 1):
        out.append(x)
        x = apply(M, x)
    return b, out


def digit(b, v, x):
    return x >> b*v & (1 << b) - 1


def traces(b, powers):
    return [sum(digit(b, u, x) for u, x in enumerate(V)) for V in powers]


def ceils(w, x):
    return sum(-(-a // b) for a, b in zip(x, w))


def weights(M, scale=1000):
    w = [1]*len(M)
    for _ in range(60):
        w = [a + 1 for a in apply(M, w)]
    return [max(1, a*scale // max(w)) for a in w]


def upper(M, w, top):
    out, x = [], w
    for _ in range(top):
        out.append(x)
        x = apply(M, x)
    return out


def record(job):
    r, c = job
    M = rows_of(r, c)
    b, P = packed(M, c[0], N + C)
    T = traces(b, P)[:N + C]
    w = min((weights(M, s) for s in (1, 10, 100, 1000)), key=lambda w: (
        max(-(-a // d) for a, d in zip(upper(M, w, C + 1)[C], w)), ceils(w, upper(M, w, N + C)[N]), sum(w)))
    U = upper(M, w, N + C)
    v = max(range(len(M)), key=lambda v: (digit(b, v, P[C][v]), digit(b, v, P[N][v]) + digit(b, v, P[N+1][v]), -v))
    m = 0
    for x, y in zip(P[N], P[N + C]):
        for s in range(len(M)):
            m = gcd(m, digit(b, s, y) - digit(b, s, x))
    return job, dict(c=c, r=r, T=T, v=v, lg=digit(b, v, P[C][v]),
                     lo=[digit(b, v, P[N+i][v]) for i in range(C)], w=w,
                     hg=max(-(-a // d) for a, d in zip(U[C], w)),
                     hi=[ceils(w, U[N+i]) for i in range(C)], m=m)


def residue(x, m):
    return x % m if m else x


def grow(x, y, q):
    return y['hg'] <= x['lg'] >= 1 and all(
        y['hi'][i] < x['lo'][i] for i in range(C) if (N+i) % 2 == q)


def separates(x, y, q):
    """(near widths left open, far widths settled) by this count."""
    near = frozenset(n for n in range(5, N) if n % 2 == q and x['T'][n] == y['T'][n])
    m = gcd(x['m'], y['m'])
    far = grow(x, y, q) or grow(y, x, q) or all(
        residue(x['T'][N+i], m) != residue(y['T'][N+i], m) for i in range(C) if (N+i) % 2 == q)
    return near, far


def needs(E, O, d):
    return (d[2] or d[3]) and ((d[1] and d[3]) or O) if E else d[0] and d[2] and O


class Plan:
    def __init__(self, recs, small):
        self.recs, self.small = recs, small
        self.use = {r: set(KINDS) for r in REPS}
        self.extra, self.gaps = set(), {}
        self.memo = {}

    def apart(self, a, b, q):
        near, far = None, (a, b, q) in self.extra
        for c in KINDS:
            if c in self.use[a] and c in self.use[b]:
                key = a, b, q, c
                if key not in self.memo:
                    self.memo[key] = separates(self.recs[a, c], self.recs[b, c], q)
                n, f = self.memo[key]
                near = n if near is None else near & n
                far = far or f
        near = {n for n in (near or range(5, N)) if n % 2 == q} if near is None or near else set()
        return {n for n in near if (a, b, n) not in self.gaps}, far

    def settled(self, a, b, q):
        near, far = self.apart(a, b, q)
        return far and not near

    def ok(self, a, b):
        d = [x != y for x, y in zip(self.small[a], self.small[b])]
        E, O = (self.settled(a, b, q) for q in (0, 1))
        return needs(E, O, d)


def direct(r):
    """The labels stat1 to stat4 of LeanGCT/SmallRings.lean."""
    from width_pairs import graph

    def col(f):
        return sum(f[x] == f[y] for x in range(len(f)) for y in range(len(f)))

    def fix(f):
        return sum(x == y for x, y in enumerate(f))

    def then(f, g):
        return [g[x] for x in f]
    f1, f2, f3, f4 = (graph(r, n) for n in (1, 2, 3, 4))
    g3, g4 = then(f3, f3), then(f4, f4)
    return (fix(f1), fix(f2) + 5*col(f2),
            col(f3) + 65*(fix(g3) + 9*(col(g3) + 65*fix(then(g3, f3)))),
            col(f4) + 257*(sum(x == y for x, y in zip(f4, g4)) + 17*(fix(g4) + 17*fix(then(g4, g4)))))


def cyclic(job):
    """Residues with a longer period."""
    a, b, q = job
    for period in (24, 48, 96):
        for c in KINDS[:4]:
            if c == (1, 1, 0) or c[0] == 2 or c[1] == 2:
                g, t = 0, []
                for r in (a, b):
                    M = rows_of(r, c)
                    e, P = packed(M, c[0], N + period)
                    t.append(traces(e, P))
                    for x, y in zip(P[N], P[N + period]):
                        for s in range(len(M)):
                            g = gcd(g, digit(e, s, y) - digit(e, s, x))
                for m in range(2, 300):
                    if g % m == 0 and all((t[0][n] - t[1][n]) % m for n in range(N, N + period) if n % 2 == q):
                        return job, dict(a=a, b=b, q=q, c=c, C=period, m=m)
    return job, None


def slow(job):
    """Growth over a longer window."""
    a, b, q = job
    best, tables = None, {}
    for c, top in SLOW:
        edges = 2**(c[0]*(2*c[2] + 1))
        M = {r: rows_of(r, c) for r in (a, b)}
        for x, y in ((a, b), (b, a)):
            w, heavy = weights(M[y]), weights(M[x])
            v = heavy.index(max(heavy))
            U = upper(M[y], w, top)
            bound = [ceils(w, z) for z in U]
            low = [z[v] for z in upper(M[x], [int(u == v) for u in range(len(w))], top)]
            for m, p in sorted(((m, p) for m in range(24, top, 24) for p in range(12, top-m+1, 12)), key=sum):
                if best and edges*(m + p) >= best[0]:
                    break
                if not (low[p] and all(s <= low[p]*t for s, t in zip(U[p], w)) and all(
                        bound[n] < low[n] for n in range(m, m + p) if n % 2 == q)):
                    continue
                for d in KINDS + [(1, 4, 0), (2, 2, 2)]:
                    if (d, m) not in tables:
                        e = [traces(*packed(rows_of(r, d), d[0], m)) for r in (a, b)]
                        tables[d, m] = all(e[0][n] != e[1][n] for n in range(N, m + 1) if n % 2 == q)
                    if tables[d, m]:
                        best = edges*(m + p), dict(a=x, b=y, q=q, d=d, c=c, M=m, C=p, v=v, g=low[p], w=w)
                        break
                if best and best[0] == edges*(m + p):
                    break
    return job, best and best[1]


def bits(a, b, d, q, lo, hi):
    """Least j such that the traces differ modulo 2^j at every width lo..hi of parity q."""
    t = [traces(*packed(rows_of(r, d), d[0], hi)) for r in (a, b)]
    return max(((t[0][n] ^ t[1][n]) & -(t[0][n] ^ t[1][n])).bit_length()
               for n in range(lo, hi + 1) if n % 2 == q)


def gap(job):
    """A count that separates two rules at one small width."""
    a, b, n = job
    for d in KINDS + GAPS:
        t = [traces(*packed(rows_of(r, d), d[0], n))[n] for r in (a, b)]
        if t[0] != t[1]:
            return job, d
    return job, None


def main():
    with Pool(6) as pool:
        recs = dict(pool.imap_unordered(record, [(r, c) for c in reversed(KINDS) for r in REPS], 4))
        small = {r: direct(r) for r in REPS}
        plan = Plan(recs, small)
        pairs = [(a, b) for i, a in enumerate(REPS) for b in REPS[i+1:]]
        weak = [p for p in pairs if not plan.ok(*p)]
        want = [(a, b, n) for a, b in weak for q in (0, 1) for n in sorted(plan.apart(a, b, q)[0])]
        plan.gaps = {j: d for j, d in pool.imap_unordered(gap, want) if d}
        open_ = [(a, b, q) for a, b in weak for q in (0, 1) if not plan.apart(a, b, q)[0] and not plan.apart(a, b, q)[1]]
        found = {j: ('Cyclic', x) for j, x in pool.imap_unordered(cyclic, open_) if x}
        for j, x in pool.imap_unordered(slow, [j for j in open_ if j not in found], 1):
            if x:
                found[j] = 'Slow', x
    plan.extra = set(found)
    bad = [p for p in pairs if not plan.ok(*p)]
    print('Unsettled pairs:', bad)
    if bad:
        sys.exit(1)
    for c in reversed(KINDS):                 # drop records nobody needs
        for r in REPS:
            plan.use[r].discard(c)
            if not all(plan.ok(min(r, s), max(r, s)) for s in REPS if s != r):
                plan.use[r].add(c)
    for j in sorted(found):
        plan.extra.discard(j)
        if not plan.ok(j[0], j[1]):
            plan.extra.add(j)
    for j in sorted(plan.gaps):
        d = plan.gaps.pop(j)
        if not plan.ok(j[0], j[1]):
            plan.gaps[j] = d
    assert all(plan.ok(*p) for p in pairs)
    print('Records:', {c: sum(c in plan.use[r] for r in REPS) for c in KINDS}, 'own certificates:', len(plan.extra), 'single widths:', plan.gaps)
    for j in sorted(plan.extra):
        k, x = found[j]
        print(j, k, {i: x[i] for i in ('c', 'd', 'M', 'C') if i in x})
    return plan, found


HEAD = """module
public import LeanGCT.{base}

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

"""
TAIL = '\nend LeanGCT.Classification.Widths\n'


def wrap(text, width=98):
    """Break long lines after commas."""
    out = []
    for line in text.split('\n'):
        while len(line) > width and ',' in line[:width]:
            cut = line.rfind(',', 0, width) + 1
            out.append(line[:cut])
            line = '    ' + line[cut:].lstrip()
        out.append(line)
    return '\n'.join(out)


def write(name, base, body):
    (OUT / f'{name}.lean').write_text(wrap(HEAD.format(base=base) + body.strip('\n') + '\n' + TAIL))


def lean_record(x):
    return (f"⟨{lean_kind(x['c'])}, {x['r']}, {x['T']}, {x['v']}, {x['lg']}, {x['lo']}, {x['w']}, "
            f"{x['hg']}, {x['hi']}, {x['m']}⟩")


def lean_slow(name, x):
    """A table of residues up to M, then growth. See LeanGCT/Machine.lean."""
    a, b, q, d, c, M, C, v, g, w = (x[f] for f in 'abqdcMCvgw')
    j = bits(a, b, d, q, N, M)
    low = [z[v] for z in upper(rows_of(a, c), [int(u == v) for u in range(len(w))], M + C)]
    X = [low[M+i] if (M+i) % 2 == q else 0 for i in range(C)]
    s = max(w).bit_length()
    W = sum(z << s*u for u, z in enumerate(w))
    out = ''
    for i, r in enumerate((a, b), 1):
        T = [t % 2**j for t in traces(*packed(rows_of(r, d), d[0], M))]
        out += f'theorem {name}_t{i} : tableOK ({lean_kind(d)}) {r} {j} {M} {T} = true := by decide +kernel\n'
    out += f'theorem {name}_lo : lowOK ({lean_kind(c)}) {a} {v} {g} {M} {C} {X} = true := by decide +kernel\n'
    out += f'theorem {name}_hi : highOK ({lean_kind(c)}) {b} {s} {W} {q} {g} {M} {C} {X} = true := by\n  decide +kernel\n'
    return out + (f'theorem {name}_of : Far {N} {a} {b} {q} :=\n  far_of (by decide) (by decide) (by decide) '
                  f'(table_spec {name}_t1) (table_spec {name}_t2)\n    (by decide +kernel) '
                  f'(low_spec {name}_lo) (high_spec (by decide) {name}_hi)\n')


def emit(plan, found):
    OUT.mkdir(exist_ok=True)
    for old in OUT.glob('*.lean'):
        old.unlink()
    parts = [REPS[i::16] for i in range(16)]
    for i, part in enumerate(parts):
        body = ''
        for r in part:
            recs = ',\n  '.join(lean_record(plan.recs[r, c]) for c in KINDS if c in plan.use[r])
            s = plan.small[r]
            body += f'def rule{r} : Entry := ⟨{r}, {s[0]}, {s[1]}, {s[2]}, {s[3]}, [\n  {recs}]⟩\n'
            body += f'theorem rule{r}_ok : rule{r}.check {N} {C} = true := by decide +kernel\n\n'
        write(f'Rules{i}', 'Pairs', body)
    def edges(c):
        return 2**(c[0]*(2*max(c[1:]) + 1))

    def cost(j):
        x = found[j][1]
        return edges(x['c'])*(x.get('M', N) + x['C']) + (edges(x['d'])*x['M'] if 'd' in x else 0)
    own_parts = [[] for _ in range(16)]       # most expensive first, each to the lightest file
    for j in sorted(plan.extra, key=lambda j: (-cost(j), j)):
        min(own_parts, key=lambda part: sum(map(cost, part))).append(j)
    names = []
    for i, part in enumerate(own_parts):
        body = ''
        for j in part:
            k, x = found[j]
            a, b, q = j
            name = f'far{a}_{b}_{q}'
            if k == 'Slow':
                body += lean_slow(name, x)
                term = name + '_of'
            else:
                fields = ', '.join(str(lean_kind(x[f]) if f == 'c' else x[f]) for f in 'abqcCm')
                term = f'Cyclic.far (x := ⟨{fields}⟩) (by decide) (by decide +kernel)'
            if x['a'] != a:
                term = f'({term}).symm'
            body += f'theorem {name} : Far {N} {a} {b} {q} :=\n  {term}\n\n'
            names.append((j, f'far{a}_{b}_{q}'))
        if max(found[j][1].get('M', 0) for j in part) > 300:   # long lists
            body = 'set_option maxHeartbeats 2000000\n\n' + body
        write(f'Own{i}', 'Pairs', body)
    gaps = [(j, d) for j, d in sorted(plan.gaps.items()) if d[1] < 5]
    left = [j for j, d in sorted(plan.gaps.items()) if d[1] >= 5]
    assert left == [(35, 41, 5), (35, 43, 5), (41, 43, 5)], left   # see LeanGCT/Five.lean
    runs = []                                 # one certificate for neighbouring widths
    for (a, b, n), d in sorted(gaps, key=lambda g: (g[0][0], g[0][1], g[0][2] % 2, g[0][2])):
        if runs and runs[-1][:3] == [a, b, d] and runs[-1][3][-1] % 2 == n % 2:
            t = [traces(*packed(rows_of(r, d), d[0], n)) for r in (a, b)]
            if all(t[0][i] != t[1][i] for i in range(runs[-1][3][0], n + 1, 2)):
                runs[-1][3].append(n)
                continue
        runs.append([a, b, d, [n]])
    runs.sort(key=lambda g: -2**(g[2][0]*(2*max(g[2][1:]) + 1)) * (3**g[2][1] + g[3][-1]))
    for i in range(4):
        body = ''
        for a, b, d, ns in runs[i::4]:
            lo, hi = ns[0], ns[-1]
            body += (f'theorem gap{a}_{b}_{lo} : between ({lean_kind(d)}) {a} {b} {lo % 2} {bits(a, b, d, lo % 2, lo, hi)} {lo} {hi} = true := by\n'
                     '  decide +kernel\n')
            for n in ns:
                body += (f'theorem one{a}_{b}_{n} : ¬Small.iso {n} {a} {b} :=\n  trace_separates ({lean_kind(d)}) '
                         f'(by decide) (between_spec gap{a}_{b}_{lo} (by decide) (by decide) rfl)\n')
            body += '\n'
        write(f'Gaps{i}', 'Pairs', body)
    imports = '\n'.join(f'public import LeanGCT.Widths.{m}' for m in
                        [f'Rules{i}' for i in range(1, 16)] + [f'Own{i}' for i in range(16)] + [f'Gaps{i}' for i in range(4)])
    names.sort()
    ones = sorted([(j, f'one{j[0]}_{j[1]}_{j[2]}') for j in plan.gaps])
    show = lambda l: ', '.join(f'({a},{b},{c})' for (a, b, c), _ in l)

    def proof(l):
        return '\n'.join(['    intro t ht', '    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht',
                          '    rcases ht with ' + ' | '.join(['rfl']*len(l))] + [f'    · exact {n}' for _, n in l])
    cases = '\n'.join(f'  · exact Entry.good rule{r}_ok' for r in REPS)
    write('Data', 'Widths.Rules0', f"""
def entries : List Entry := [{', '.join(f'rule{r}' for r in REPS)}]

theorem entries_good : ∀ a ∈ entries, a.Good {N} {C} := by
  intro a ha
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with {' | '.join(['rfl']*88).replace(' | ', ' |, ').replace(',', '')}
{cases}

theorem entries_names : entries.map Entry.r = species := by decide +kernel

def extra : Extra {N} where
  far := [{show(names)}]
  one := [{show(ones)}]
  hfar := by
{proof(names)}
  hone := by
{proof(ones)}
""")
    f = OUT / 'Data.lean'
    f.write_text(f.read_text().replace('public import LeanGCT.Widths.Rules0',
                                       'public import LeanGCT.Widths.Rules0\n' + imports + '\npublic import LeanGCT.Five'))
    blocks = [(0, 6), (6, 7), (13, 7), (20, 8), (28, 10), (38, 12), (50, 16), (66, 22)]
    for i, (at, size) in enumerate(blocks):
        write(f'Block{i}', 'Widths.Data',
              f'theorem block{i} : block extra.far extra.one {N} {C} entries {at} {size} = true := by decide +kernel\n')


if __name__ == '__main__':
    emit(*main())
