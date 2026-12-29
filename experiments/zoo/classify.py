"""Build the rule lookup from the same invariants as LeanGCT.Classification."""
from collections import Counter
import csv
import json
from pathlib import Path

from discover import representative, step

here = Path(__file__).resolve().parent
docs = here.parents[1] / 'docs'


def counts(r, n):
    f = [step(r, x, n) for x in range(1 << n)]
    image = [f[f[y]] for y in f] if n == 3 else f
    return (sum(x == y for x, y in enumerate(image)),
            sum(d*d for d in Counter(f).values()))


def table():
    groups = {}
    rows = []
    for r in range(256):
        sig = (*counts(r, 3), *counts(r, 4))
        species = groups.setdefault(sig, r)
        if species != representative(r):
            raise ValueError(f'Inconsistent signature at rule {r}')
        rows.append([r, species, *sig])
    assert len(groups) == 88
    return rows


def build():
    rows = table()
    with (docs / 'classification.csv').open('w', newline='') as out:
        csv.writer(out, lineterminator='\n').writerows([
            ['rule', 'representative', 'fixed_after_3_width_3', 'collisions_width_3',
             'fixed_after_1_width_4', 'collisions_width_4'], *rows])
    with (here / 'matches.csv').open() as src:
        data = csv.reader(src)
        assert next(data)[2:] == list(map(str, range(3, 17)))
        widths = {a + ',' + b: ''.join(v) for a, b, *v in data}
    page = (here / 'classify.html').read_text(encoding='utf-8')
    page = page.replace('/*RULES*/', json.dumps(rows, separators=(',', ':')))
    page = page.replace('/*WIDTHS*/', json.dumps(widths, separators=(',', ':')))
    (docs / 'classify.html').write_text(page, encoding='utf-8')


if __name__ == '__main__':
    build()
