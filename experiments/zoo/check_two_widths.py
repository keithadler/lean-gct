"""Independent small-ring check. Run with Python 3, standard library only.

No project imports, classification tables or fixed-size graph hashes.
This tests finite cases. The all-width implication needs the symmetry argument.
"""
from itertools import product, combinations
from collections import Counter


def graph(rule, width):
    def step(x):
        return tuple((rule >> (4*x[i-1] + 2*x[i] + x[(i+1) % width])) & 1
                     for i in range(width))
    return {x: step(x) for x in product((0, 1), repeat=width)}


def shape(f):
    """Canonical form of a finite endofunction, keeping directed cycles."""
    # After |X| iterations the image consists exactly of cycle vertices.
    cyclic = set(f)
    for _ in f:
        cyclic = {f[x] for x in cyclic}

    def branch(x):
        return tuple(sorted(branch(y) for y in f if y not in cyclic and f[y] == x))

    remaining = set(cyclic)
    components = []
    while remaining:
        x = next(iter(remaining))
        cycle = []
        while x in remaining:
            remaining.remove(x)
            cycle.append(branch(x))
            x = f[x]
        # Each component has a unique directed cycle with no distinguished start.
        components.append(min(tuple(cycle[i:] + cycle[:i]) for i in range(len(cycle))))
    return tuple(sorted(components))


def symmetry(rule):
    def transform(reverse, swap):
        total = 0
        for i, bits in enumerate(product((0, 1), repeat=3)):
            a, b, c = bits[::-1] if reverse else bits
            j = 4*(a ^ swap) + 2*(b ^ swap) + (c ^ swap)
            total += (((rule >> j) & 1) ^ swap) << i
        return total
    return min(transform(r, s) for r, s in product((0, 1), repeat=2))


def counts(f):
    steps = 3 if len(f) == 8 else 1
    def returns(x):
        y = x
        for _ in range(steps):
            y = f[y]
        return y == x
    return sum(map(returns, f)), sum(d*d for d in Counter(f.values()).values())


def main():
    rules = range(256)
    shapes = {n: [shape(graph(r, n)) for r in rules] for n in range(1, 5)}
    signatures = [counts(graph(r, 3)) + counts(graph(r, 4)) for r in rules]
    reps = list(map(symmetry, rules))
    for widths in (w for k in range(1,5) for w in combinations(range(1,5), k)):
        print('Widths', widths, 'classes', len({tuple(shapes[n][r] for n in widths)
                                                for r in rules}))
    for a, b in combinations(rules, 2):
        both = all(shapes[n][a] == shapes[n][b] for n in (3, 4))
        if not (both == (reps[a] == reps[b]) == (signatures[a] == signatures[b])):
            raise ValueError((a, b))
    print('All 32,640 unordered pairs agree across graphs, signatures and symmetries.')
    for n in [3, 4]:
        representatives = sorted(set(reps))
        pairs = [(a,b) for a,b in combinations(representatives, 2)
                 if shapes[n][a] == shapes[n][b]]
        print('Width', n, 'extra pairs', len(pairs))
        if n == 4:
            print('Representatives:', pairs)
    for i in range(4):
        reduced = [s[:i]+s[i+1:] for s in signatures]
        witness = next(((a,b) for a,b in combinations(sorted(set(reps)), 2)
                        if reduced[a] == reduced[b]), None)
        print('Omit measurement', i+1, 'classes', len(set(reduced)), 'example', witness)


if __name__ == '__main__':
    main()
