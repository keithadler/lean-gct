"""Question 1 report: minimal automata of the twin pairs."""
import sys
from common import table
from minimize import refine, quotient, canonical, indegrees

PAIRS = [(10, 34), (24, 46), (136, 160), (15, 170), (23, 178), (77, 232), (105, 150)]
sys.path.insert(0, '../zoo')
from discover import shape as full_signature


def mini(rule, n):
    f = table(rule, n)
    return quotient(f, refine(f, indegrees(f)))


def main(widths):
    print("Y = minimal automata isomorphic, . = not.  sizes |min a|/|min b|.")
    print("row 2 of each pair: the full 2^n-vertex graphs, from discover.py's signature.")
    for a, b in PAIRS:
        mins, fulls = [], []
        for n in widths:
            qa, qb = mini(a, n), mini(b, n)
            mins.append(f"{'Y' if canonical(list(qa)) == canonical(list(qb)) else '.'}"
                        f"{len(qa)}/{len(qb)}")
            t = {}
            fulls.append('Y' if full_signature(table(a, n), t) == full_signature(table(b, n), t) else '.')
        print(f"{a:>4}/{b:<4} min  " + " ".join(f"{c:>9}" for c in mins))
        print(f"{'':>9} full " + " ".join(f"{c:>9}" for c in fulls))


if __name__ == '__main__':
    main(range(3, 16))
