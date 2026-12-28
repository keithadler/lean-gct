"""Exhaust the center-pair backgrounds using one bit per background (Python 3.10+)."""
from fractions import Fraction


def differences(t, *, trim=False):
    n = 1 << (2*t - 1)
    ones = (1 << n) - 1
    # Bit b of column i is bit i of the background number b.
    columns = []
    for i in range(2*t - 1):
        block = 1 << i
        pattern = ((1 << block) - 1) << block
        while 2*block < n:
            pattern |= pattern << (2*block)
            block *= 2
        columns.append(pattern)

    if trim:
        for i in range(1, t//5 + 1):
            columns[-i] = 0

    def corner(x, y):
        row = columns[:t] + [x, y] + columns[t:]
        while len(row) > 1:
            row = [l ^ (c | r) for l, c, r in zip(row, row[1:], row[2:])]
        return row[0]

    base = corner(0, 0)
    diffs = [base ^ corner(x, y) for x, y in [(ones, 0), (0, ones), (ones, ones)]]
    return n, diffs


def stats(t, *, trim=False):
    n, diffs = differences(t, trim=trim)
    ones = (1 << n) - 1
    counts = []
    biases = []
    for k in range(8):
        match, parity = ones, 0
        for i, d in enumerate(diffs):
            if k & (1 << i):
                match &= d
                parity ^= d
            else:
                match &= ones ^ d
        counts.append(match.bit_count())
        biases.append(Fraction(n - 2*parity.bit_count(), n))
    assert sum(counts) == n
    collision = Fraction(sum(c*c for c in counts), n*n)
    assert 8*collision == sum(x*x for x in biases)
    return collision, biases[1:]


if __name__ == '__main__':
    print('t,collision,b1,b2,b3,b4,b5,b6,b7')
    for t in range(1, 13):
        p, bs = stats(t)
        print(t, p, *bs, sep=',')
    assert stats(4)[0] == Fraction(77, 512) < Fraction(679, 4096) == stats(5)[0]

    # Compare the seven biases before and after fixing the far right to zero.
    rate = 8 * Fraction(41, 64)**5
    for t in range(1, 13):
        full = stats(t)[1]
        trimmed = stats(t, trim=True)[1]
        delta = max(abs(x - y) for x, y in zip(full, trimmed))
        assert delta <= rate**(t//5)
    assert delta == Fraction(27, 524288)
