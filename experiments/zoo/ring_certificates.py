"""Write the statements that Lean checks for part (iii) of Theorem 7.

Usage: python3 experiments/zoo/ring_certificates.py   (instant, standard library only)
Writes LeanGCT/Rings/*.lean. Nothing here is trusted: Lean's kernel evaluates every check.

For each width n from 1 to 24, STEPS[n] steps of Rule 7739 bring every row to one that
satisfies F^2 = S, or F^6 = S^3, or one of two exceptions at widths 11 and 22. Lean runs all
2^n rows, 2^16 at a time. See LeanGCT/Tables.lean and LeanGCT/Loops.lean. At width 25 it lists
every row that five steps of S^-1 F bring back.
"""
from pathlib import Path

OUT = Path(__file__).resolve().parents[2] / 'LeanGCT' / 'Rings'
STEPS = [0, 1, 1, 1, 4, 4, 5, 6, 10, 8, 12, 22, 18, 29, 26, 25, 26, 28, 26, 32, 33, 31, 40, 41, 40]
RETURN = [7576807, 15153614, 20565619, 27060025, 30307228]
M, PART = 16, 32
HEAD = """module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

"""


def blocks(name, statement, lo, hi):
    out = ''
    for c in range(lo, hi):
        out += f'theorem {name}_{c} : {statement(c)} = true := by decide +kernel\n'
    chain = f'(Between.nil _ {lo})' if lo == hi else f'Between.nil _ {lo}'
    for c in range(lo, hi):
        chain = f'({chain}).snoc {name}_{c}'
    return out + f'theorem {name}_from{lo} : Between (fun c => {statement("c")} = true) {lo} {hi} :=\n  {chain}\n\n'


def main():
    OUT.mkdir(exist_ok=True)
    for old in OUT.glob('*.lean'):
        old.unlink()
    files = {}
    for n in range(1, 26):
        m = min(n, M)
        total = 2**(n - m)
        if n < 25:
            name, say = f'w{n}', lambda c, n=n, m=m: f'check {n} {m} {STEPS[n]} {c}'
        else:
            name, say = 'w25', lambda c, m=m: f'fixedIn {m} {c} returns'
        size = PART if n < 25 else 128
        for i, lo in enumerate(range(0, total, size)):
            f = 'Small' if n < 21 else f'W{n}_{i}'
            pre = f'def returns : List ℕ := {RETURN}\n\n' if f == 'W25_0' else ''
            files[f] = files.get(f, '') + pre + blocks(name, say, lo, min(total, lo + size))
    for f, body in files.items():
        head = HEAD
        if f.startswith('W25_') and f != 'W25_0':
            head = head.replace('LeanGCT.Loops', 'LeanGCT.Rings.W25_0')
        (OUT / f'{f}.lean').write_text(head + body + 'end LeanGCT.Wide.Rings\n')
    print(len(files), 'files')


if __name__ == '__main__':
    main()
