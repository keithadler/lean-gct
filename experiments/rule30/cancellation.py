"""Exact cancellation by blocks of left input bits. Python 3.10+."""
from fractions import Fraction
from collections import Counter
from exact import differences


def bounds(t):
    n, diffs = differences(t)
    for m in range(1, 8):
        signs = 0
        for i, diff in enumerate(diffs):
            if m & (1 << i):
                signs ^= diff
        # The first background bit changes only the common complement.
        # Each byte holds the four signs for the next two bits, twice each.
        data = signs.to_bytes(n // 8, 'little')
        hist = Counter(data)
        assert all(b.bit_count() in (0, 4, 8) and (b & 85) == ((b >> 1) & 85)
                   for b in hist)
        plus, minus = Fraction(hist[0], len(data)), Fraction(hist[255], len(data))
        bias = Fraction(n - 2*signs.bit_count(), n)
        assert bias == plus - minus
        # Group by the entire left half before applying the triangle inequality.
        stride = 1 << (t - 3)
        full = Fraction(sum(abs(8*stride - 2*int.from_bytes(
            data[i:i+stride], 'little').bit_count())
            for i in range(0, len(data), stride)), n)
        assert abs(bias) <= full <= plus + minus
        yield m, bias, plus, minus, plus + minus, full


if __name__ == '__main__':
    print('depth,mask,bias,positive,negative,surviving,whole_left_bound')
    for t in range(3, 13):
        rows = list(bounds(t))
        assert sum(r[4] for r in rows) >= 1
        for row in rows:
            print(t, *row, sep=',')
