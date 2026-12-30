"""Question 3: can the conjugacy be realised by a finite-window cellular map?

A radius-r block map h is translation invariant, so the identity
h(F_a x) = F_b(h x) holds on every ring if and only if it holds on the
bi-infinite line, and on the line it is a *finite* condition: the value of
each side at cell 0 depends only on the window x[-r-1 .. r+1].  Enumerating
those 2^(2r+3) windows gives one constraint per window over the 2^(2r+1)
unknown truth-table bits of h, each constraint touching at most four bits.
Depth-first search with forced-value propagation then settles the question
exactly, with no appeal to a particular ring size.

Reflection is not a block map, so the reflected coordinates of the Lean proof
are covered by also intertwining Rule 66 (the reflection of Rule 24) with
Rule 46.  Complementation *is* a radius-0 block map and so is already inside
the search space, as is any rotation.
"""
from itertools import product


def rule_bit(rule, l, c, r):
    return rule >> (l * 4 + c * 2 + r) & 1


def constraints(a, b, r):
    """One constraint (v, u_left, u_mid, u_right) per window, meaning
    h[v] == rule_bit(b, h[u_left], h[u_mid], h[u_right])."""
    W = 2 * r + 3                      # window x[-r-1 .. r+1], bit j = cell j-(r+1)
    out = set()
    for w in range(1 << W):
        def cell(i):
            return w >> (i + r + 1) & 1
        # v: the window of F_a x at cells -r..r
        v = 0
        for i in range(-r, r + 1):
            if rule_bit(a, cell(i - 1), cell(i), cell(i + 1)):
                v |= 1 << (i + r)
        # u_k: the window of x at cells k-r..k+r, for k = -1, 0, 1
        u = []
        for k in (-1, 0, 1):
            t = 0
            for i in range(k - r, k + r + 1):
                if cell(i):
                    t |= 1 << (i - (k - r))
            u.append(t)
        out.add((v, u[0], u[1], u[2]))
    return sorted(out)


def solve(a, b, r, limit=None, sink=None):
    """All radius-r block maps h with h . F_a = F_b . h, as truth tables.

    With `sink` the solutions are streamed to that callable and not stored,
    which matters at radius >= 4 where a loose system can have billions.
    Returns the solution list, or the solution count when `sink` is given.
    """
    nvar = 1 << (2 * r + 1)
    cons = constraints(a, b, r)
    touching = [[] for _ in range(nvar)]
    for c in cons:
        for x in set(c):
            touching[x].append(c)
    val = [None] * nvar
    sols = []
    found = [0]

    def consistent(c):
        v, l, m, rr = c
        if None in (val[l], val[m], val[rr]):
            return True
        want = rule_bit(b, val[l], val[m], val[rr])
        return val[v] is None or val[v] == want

    def propagate(queue):
        """Assign values forced by a constraint with a single unknown."""
        trail = []
        while queue:
            c = queue.pop()
            v, l, m, rr = c
            unknown = [x for x in (v, l, m, rr) if val[x] is None]
            if not unknown:
                if not consistent(c):
                    return None
                continue
            if len(set(unknown)) > 1:
                continue
            u = unknown[0]
            ok = [t for t in (0, 1) if try_value(u, t, c)]
            if not ok:
                return None
            if len(ok) == 1:
                val[u] = ok[0]
                trail.append(u)
                queue.extend(touching[u])
        return trail

    def try_value(u, t, c):
        old, val[u] = val[u], t
        good = consistent(c)
        val[u] = old
        return good

    order = sorted(range(nvar), key=lambda x: -len(touching[x]))

    def dfs(k):
        if limit is not None and found[0] >= limit:
            return
        while k < nvar and val[order[k]] is not None:
            k += 1
        if k == nvar:
            found[0] += 1
            if sink is None:
                sols.append(tuple(val))
            else:
                sink(tuple(val))
            return
        x = order[k]
        for t in (0, 1):
            val[x] = t
            if all(consistent(c) for c in touching[x]):
                trail = propagate(list(touching[x]))
                if trail is not None:
                    dfs(k + 1)
                for y in (trail or []):
                    val[y] = None
            val[x] = None

    dfs(0)
    return found[0] if sink is not None else sols


def apply_block(h, x, n, r):
    """Apply a radius-r block map cellwise to a row of n cells."""
    out = 0
    for i in range(n):
        w = 0
        for j in range(-r, r + 1):
            if x >> ((i + j) % n) & 1:
                w |= 1 << (j + r)
        if h[w]:
            out |= 1 << i
    return out
