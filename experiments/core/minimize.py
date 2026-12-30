"""Question 1: minimize each rule's ring transition graph as an automaton.

A ring transition graph is a *one-letter* deterministic automaton: one input
symbol (``step'') and no accepting set.  Indistinguishability is therefore
meaningless until an output is chosen, and the two extreme choices are both
degenerate:

  * output nothing            -> every state is indistinguishable, the minimal
                                 automaton is a single state for every rule;
  * output the state itself   -> no two states agree, minimisation is the
                                 identity and tells us nothing new.

The one output that is intrinsic to the *unlabelled* graph -- the thing graph
isomorphism already sees -- is the in-degree.  Moore minimisation with that
output computes the coarsest partition in which x ~ y whenever
indegree(F^k x) = indegree(F^k y) for every k.  Two graphs are isomorphic only
if these quotients are isomorphic, so the quotient is a genuine invariant and a
genuine compression.  This module computes it, and also the quotient for a few
other natural observables.
"""
from common import table, reflected, core


def refine(f, out):
    """Moore/Hopcroft refinement of a one-letter automaton with output `out`."""
    part = {}
    block = [part.setdefault(o, len(part)) for o in out]
    while True:
        key = {}
        nxt = [key.setdefault((block[x], block[f[x]]), len(key)) for x in range(len(f))]
        if len(key) == len(set(block)):
            return block
        block = nxt


def quotient(f, block):
    """The induced map on blocks, as a tuple indexed by block id."""
    g = [None] * len(set(block))
    for x in range(len(f)):
        g[block[x]] = block[f[x]]
    return tuple(g)


def indegrees(f):
    d = [0] * len(f)
    for y in f:
        d[y] += 1
    return d


def observables(f, n):
    c = core(f)
    return {
        'indegree': indegrees(f),
        'is-core': [int(x in c) for x in range(len(f))],
        'weight': [bin(x).count('1') for x in range(len(f))],
        'nothing': [0] * len(f),
    }


def canonical(g, types=None):
    """Canonical form of a functional graph.

    Trees are encoded as nested sorted tuples -- no integer dictionary, so two
    graphs are comparable without sharing state (the bug this avoids: integer
    tree ids depend on traversal order).  Each cyclic component becomes the
    least rotation of its word of tree shapes.
    """
    succ = [g[x] for x in range(len(g))]   # accept a list or a dict keyed 0..N-1;
    g = succ                                # `for y in g` over a dict yields keys
    deg = [0] * len(g)
    ch = [[] for _ in g]
    for y in succ:
        deg[y] += 1
    shape = [None] * len(g)

    q = [i for i, d in enumerate(deg) if not d]
    for x in q:
        shape[x] = tuple(sorted(ch[x]))
        y = g[x]
        ch[y].append(shape[x])
        deg[y] -= 1
        if not deg[y]:
            q.append(y)
    seen = [False] * len(g)
    cycles = []
    for x in range(len(g)):
        if deg[x] and not seen[x]:
            w, y = [], x
            while not seen[y]:
                seen[y] = True
                w.append(tuple(sorted(ch[y])))
                y = g[y]
            cycles.append(min(tuple(w[i:] + w[:i]) for i in range(len(w))))
    return (len(g), tuple(sorted(cycles)))
