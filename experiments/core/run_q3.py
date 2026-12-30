"""Question 3 report: is any conjugacy realised by a finite-window cellular map?

Rule 66 is the reflection of Rule 24, so searching 24->46 and 66->46 covers the
reflected coordinates of the Lean proof.  Complementation and rotation are
themselves block maps and need no separate treatment.
"""
from argparse import ArgumentParser
from local import solve, apply_block

BIJECTIVITY_WIDTHS = (3, 5, 7, 9, 11)


def describe(h, r):
    """Name the rare non-constant solutions in plain terms."""
    if not any(h):
        return 'constant 0'
    if all(v == 0 for v in h) or all(v == 1 for v in h):
        return 'constant'
    if r == 1 and ''.join(map(str, h)) == '00111100':
        return 'x_i xor x_{i+1}: the run-boundary map'
    return 'truth table ' + ''.join(map(str, h))


def main(radii):
    for r in radii:
        for a in (24, 66):
            sols = solve(a, 46, r)
            print(f"radius {r}:  h . F{a} = F46 . h   ->  {len(sols)} solution(s)"
                  f" out of 2^{1 << (2 * r + 1)} block maps")
            for h in sols:
                bij = all(len({apply_block(h, x, n, r) for x in range(1 << n)}) == (1 << n)
                          for n in BIJECTIVITY_WIDTHS)
                print(f"     {describe(h, r)}  --  bijective on rings "
                      f"{list(BIJECTIVITY_WIDTHS)}: {bij}")


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--radii', type=int, nargs='+', default=[1, 2, 3],
                    help='radius 4 and above can take hours')
    main(ap.parse_args().radii)
