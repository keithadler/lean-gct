"""Do the four spectral pairs compose.py misses factor on their images?

compose.py demands that u.v be elementary on every row. The paper's own swap is
weaker: Rule 24 "has its image in U, where it equals EP". So ask the weaker
question for 128/136, 130/152, 132/140 and 162/168 -- is there a pair of
elementary maps u, v with

    u.v = F_a   on the image of F_a,   and   v.u = F_b'  on the image of F_b'

for some b' in b's symmetry class? The composite is taken as a ring map, so it
need not be elementary.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'zoo'))
from common import table
from discover import representative

PAIRS = [(128, 136), (130, 152), (132, 140), (162, 168), (24, 46)]   # 24/46 as a control


def family(r):
    return [s for s in range(256) if representative(s) == representative(r)]


def image(t, n):
    return sorted(set(t))


def solve(a, b, n):
    """All (u, v, b') factoring both orders on the respective images."""
    tab = [table(r, n) for r in range(256)]
    ta = tab[a]
    Sa = image(ta, n)
    out = []
    for bp in family(b):
        tb = tab[bp]
        Sb = image(tb, n)
        for u in range(256):
            tu = tab[u]
            for v in range(256):
                tv = tab[v]
                if all(tu[tv[x]] == ta[x] for x in Sa) and \
                   all(tv[tu[x]] == tb[x] for x in Sb):
                    out.append((u, v, bp))
    return out


def main():
    widths = [5, 7, 9]
    for a, b in PAIRS:
        per = {}
        for n in widths:
            per[n] = set(solve(a, b, n))
        common = set.intersection(*per.values())
        counts = " ".join(f"n={n}:{len(per[n])}" for n in widths)
        print(f"{a:>3}/{b:<3}  {counts}   surviving every width: {len(common)}")
        for u, v, bp in sorted(common)[:4]:
            print(f"        u={u:>3} v={v:>3}  with {bp} from {b}'s class")


if __name__ == '__main__':
    main()
