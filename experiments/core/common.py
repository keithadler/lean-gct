"""Shared helpers for the twin-core investigation.

`step` is re-derived here (identical to experiments/zoo/conjugacy.py) so these
scripts can be run from this directory without a path hack.
"""


def step(rule, x, n):
    """Parallel Wolfram update, with cell i in bit i."""
    mask = (1 << n) - 1
    left = (x << 1 | x >> (n - 1)) & mask
    right = x >> 1 | (x & 1) << (n - 1)
    out = 0
    for p in range(8):
        if rule >> p & 1:
            out |= (left if p & 4 else ~left) & (x if p & 2 else ~x) & (right if p & 1 else ~right)
    return out & mask


def rev(x, n):
    """Spatial reflection of a row."""
    return int(f'{x:0{n}b}'[::-1], 2)


def table(rule, n):
    """F as a list indexed by row."""
    return [step(rule, x, n) for x in range(1 << n)]


def reflected(rule, n):
    """rev . F . rev as a list indexed by row."""
    f = table(rule, n)
    return [rev(f[rev(x, n)], n) for x in range(1 << n)]


def core(f):
    """The eventual image: the intersection of all forward images."""
    live = set(range(len(f)))
    while True:
        nxt = {f[x] for x in live}
        if nxt == live:
            return live
        live = nxt
