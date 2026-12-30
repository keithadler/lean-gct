"""Canonical signature of the eventual-image (core) subsystem of a rule."""
from common import table, core


def core_signature(rule, n):
    """The core is a permutation, so its iso type is the multiset of cycle lengths."""
    f = table(rule, n)
    c = core(f)
    seen, cycles = set(), []
    for x in sorted(c):
        if x in seen:
            continue
        k, y = 0, x
        while y not in seen:
            seen.add(y)
            y = f[y]
            k += 1
        cycles.append(k)
    return tuple(sorted(cycles))
