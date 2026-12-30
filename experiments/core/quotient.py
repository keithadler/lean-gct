"""The coarsest common factor of two maps on the same state space.

A common factor is a surjection phi with phi.f = G.phi and phi.g = G.phi for a
single G.  Equivalently phi's partition must merge f(x) with g(x) for every x
and be a congruence for f (hence for g).  Merging generators and closing under
the congruence requirement by union-find gives the unique coarsest one.
"""


class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[b] = a
        return True


def coarsest_common_factor(f, g):
    """Return the partition (list of class ids) of the coarsest common factor."""
    d = DSU(len(f))
    work = [(f[x], g[x]) for x in range(len(f)) if f[x] != g[x]]
    while work:
        a, b = work.pop()
        if d.union(a, b):
            work.append((f[a], f[b]))
            work.append((g[a], g[b]))
    return [d.find(x) for x in range(len(f))]


def classes(part):
    return len(set(part))
