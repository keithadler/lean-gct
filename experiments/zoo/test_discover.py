"""Independent brute-force checks for the signature and the new masks."""
import csv
from itertools import product, permutations
from pathlib import Path
import unittest

from discover import rotation, shape, step


class TestDiscovery(unittest.TestCase):
    def test_rotations(self):
        for n in range(1, 9):
            for w in product(range(3), repeat=n):
                self.assertEqual(rotation(w), min(w[i:]+w[:i] for i in range(n)))

    def test_unlabelled_maps(self):
        for n in range(1, 5):
            seen, reverse, types = {}, {}, {}
            for f in product(range(n), repeat=n):
                # Enumerate every renaming, independently of tree peeling.
                rows = []
                for p in permutations(range(n)):
                    row = [0]*n
                    for i in range(n):
                        row[p[i]] = p[f[i]]
                    rows.append(tuple(row))
                actual, expected = shape(f, types), min(rows)
                self.assertEqual(seen.setdefault(actual, expected), expected)
                self.assertEqual(reverse.setdefault(expected, actual), actual)

    def test_mask(self):
        for n in range(3, 17):
            m = sum((i//2 % 2) << i for i in range(n))
            for x in range(1<<n):
                self.assertEqual((step(150, x, n) ^ m) == step(105, x ^ m, n), n % 4 == 0)

    def test_table(self):
        with Path(__file__).with_name('matches.csv').open() as f:
            rows = {(int(a),int(b)): list(map(int,v)) for a,b,*v in list(csv.reader(f))[1:]}
        self.assertEqual(rows[24,46], [n%2 for n in range(3,17)])
        self.assertEqual(rows[105,150], [int(n%4==0) for n in range(3,17)])


if __name__ == '__main__':
    unittest.main()
