"""Check the C++ enumeration independently via the seven conditional parities."""
import csv
from fractions import Fraction

from exact import differences, stats


def check(t, row):
    n, ds = differences(t)
    stride = 1 << (t-3)
    width = stride * 8
    energy = worst = largest = 0
    for m in range(1, 8):
        bits = 0
        for i, d in enumerate(ds):
            if (m >> i) & 1:
                bits ^= d
        packed = bits.to_bytes(n // 8, 'little')
        partial = [abs(width - 2*int.from_bytes(packed[j:j+stride], 'little').bit_count())
                   for j in range(0, len(packed), stride)]
        energy += Fraction(sum(x*x for x in partial), n*width)
        worst = max(worst, Fraction(max(partial), width))
        largest = max(largest, Fraction(sum(partial), n))
    assert (1 + energy)/8 == Fraction(int(row['collision_numerator']), int(row['denominator']))
    for name, val in [('max_left_bound', largest), ('worst_conditional_bias', worst),
                      ('energy', energy), ('shared_collision', (1+energy)/8)]:
        assert abs(float(row[name]) - val) < 1e-12


with open('energy.csv', newline='') as f:
    rows = list(csv.DictReader(f))
assert [int(row['depth']) for row in rows] == list(range(1, 18))
for t in range(3, 13):
    check(t, rows[t-1])
print('Independent parity check passed for depths 3 to 12.')

# Exact rational checks. The observed bound is only for the enumerated depths.

excess = []
for row in rows:
    t = int(row['depth'])
    freq = [int(row[f'n{k}']) for k in range(8)]
    assert sum(freq) == 4**(t-1)
    ordinary = Fraction(sum(n*n for n in freq), sum(freq)**2)
    shared = Fraction(int(row['collision_numerator']), int(row['denominator']))
    assert Fraction(1, 8) <= ordinary <= shared <= 1
    if t <= 12:
        assert ordinary == stats(t)[0]
    excess.append(shared - Fraction(1, 8))
ratios = [y/x for x, y in zip(excess, excess[2:])]
assert max(ratios) < Fraction(15, 16)
print('Largest observed two-step ratio:', float(max(ratios)),
      'starting at depth', ratios.index(max(ratios)) + 1)
print('Depth 17 ordinary, increment, shared:', float(ordinary),
      float(shared - ordinary), float(shared))
