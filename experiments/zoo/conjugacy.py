"""Construct and check an exact Rule 24 → 46 conjugacy. No graph hashes."""
from argparse import ArgumentParser
from collections import defaultdict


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


def pair(x, n):
    """Replace each isolated i with the pair at -i-1 and -i."""
    reflected = int(f'{x:0{n}b}'[::-1], 2)
    return reflected | ((reflected << 1) & ((1 << n) - 1)) | (reflected >> (n - 1))


def conjugacy(a, b, n):
    """Extend the image map by matching remaining parents in integer order."""
    if n % 2 == 0:
        raise ValueError("The pair map requires odd width")
    images = {x: pair(x, n) for x in set(a)}
    targets = set(b)
    assert len(images) == len(targets) and set(images.values()) == targets
    leaves = defaultdict(list)
    for y in reversed(range(len(b))):
        if y not in targets:
            leaves[b[y]].append(y)
    return [images[x] if x in images else leaves[images[parent]].pop()
            for x, parent in enumerate(a)]


def check(n):
    a, b = ([step(rule, x, n) for x in range(1 << n)] for rule in (24, 46))
    if n % 2:
        h = conjugacy(a, b, n)
        assert len(set(h)) == len(a)
        assert all(h[a[x]] == b[h[x]] for x in range(len(a)))
        print(f'{n:2} cells • verified all {len(a):,} transitions')
    else:
        def fixed(f):
            return [x for x, y in enumerate(f) if x == y]
        assert fixed(a) == fixed(b) == [0]
        assert (a.count(0), b.count(0)) == (4, 2)
        print(f'{n:2} cells • unique fixed point has 4 vs 2 parents')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-width', type=int, default=19)
    args = parser.parse_args()
    for width in range(3, args.max_width + 1):
        check(width)
