"""Draw the two figures of the paper as TikZ, from computed graphs.

Usage: python3 experiments/zoo/figures.py
Standard library only. Writes paper/fig-graphs.tex and paper/fig-drift.tex.
"""
from collections import defaultdict
from math import cos, radians, sin
from pathlib import Path

PAPER = Path(__file__).resolve().parents[2] / 'paper'


def step(rule, x, reach):
    """One update of the row x, where a cell reads offsets -1 to reach."""
    n = len(x)
    out = []
    for i in range(n):
        w = 0
        for d in range(-1, reach + 1):
            w = 2*w + x[(i + d) % n]
        out.append(rule >> w & 1)
    return tuple(out)


def panel(rule, n, left, top):
    """The state graph of an elementary rule: a tree at zero and one cycle."""
    f = {}
    for k in range(2**n):
        x = tuple(k >> (n-1-i) & 1 for i in range(n))
        f[x] = step(rule, x, 1)
    zero = (0,)*n
    assert f[zero] == zero
    cycle_rows = set(f)
    for _ in f:
        cycle_rows = {f[x] for x in cycle_rows}
    children = defaultdict(list)
    for x in sorted(f):
        if x not in cycle_rows:
            children[f[x]].append(x)
    start = min(cycle_rows - {zero})
    cycle = [start]
    while f[cycle[-1]] != start:
        cycle.append(f[cycle[-1]])
    assert len(cycle) + 1 == len(cycle_rows)

    place = {}
    slot = 0

    def hang(x, depth):              # leaves take slots, parents sit above them
        nonlocal slot
        for c in children[x]:
            hang(c, depth + 1)
        if children[x]:
            xs = [place[c][0] for c in children[x]]
            here = (min(xs) + max(xs)) / 2
        else:
            here = slot*0.74
            slot += 1
        place[x] = here, -1.0*depth

    hang(zero, 0)
    width = max(slot - 1, 0)*0.74
    for x in place:
        place[x] = left + 1.75 - width/2 + place[x][0], top + 0.75 + place[x][1]
    for i, x in enumerate(cycle):
        angle = 90 - 360*i/len(cycle)
        place[x] = left + 5.75 + 0.8*cos(radians(angle)), top + 0.8*sin(radians(angle))
        many = len(children[x])
        for j, c in enumerate(children[x]):
            assert not children[c]
            a = angle + (j - (many-1)/2)*40
            place[c] = left + 5.75 + 1.7*cos(radians(a)), top + 1.7*sin(radians(a))
    assert set(place) == set(f)

    tag = f'r{rule}n{n}'
    word = lambda x: ''.join(map(str, x))
    lines = [rf'\node[font=\small] at ({left + 3.7:.2f},{top + 2.35:.2f})'
             rf' {{Rule {rule}, {n} cells}};']
    for x, (a, b) in place.items():
        style = 'hot' if f[x] == zero else 'state'
        lines.append(rf'\node[{style}] ({tag}{word(x)}) at ({a:.2f},{b:.2f}) {{{word(x)}}};')
    for x, y in f.items():
        a, b = tag + word(x), tag + word(y)
        if x == y:
            lines.append(rf'\draw[edge] ({a}) to[out=125,in=55,looseness=5] ({b});')
        elif x in cycle_rows:
            lines.append(rf'\draw[edge] ({a}) to[bend left=18] ({b});')
        else:
            lines.append(rf'\draw[edge] ({a}) -- ({b});')
    return lines


def graphs():
    lines = [r'\begin{tikzpicture}[',
             r'state/.style={draw=ink!60,rounded corners=2pt,inner sep=1.6pt,'
             r'font=\ttfamily\tiny,fill=white},',
             r'hot/.style={state,draw=accent,fill=accent!18},',
             r'edge/.style={-{Stealth[length=3.2pt]},draw=ink!80,line width=.45pt}]']
    for row, n in enumerate((3, 4)):
        for column, rule in enumerate((24, 46)):
            lines += panel(rule, n, 8.0*column, -4.6*row)
    return lines + [r'\end{tikzpicture}']


def drift():
    n, cell, steps = 25, 0.17, 25
    x = tuple(map(int, '1010101110111111000100000'))
    turn = lambda y, d: y[d % n:] + y[:d % n]          # S^d
    assert step(7739, x, 2) == turn(x, 10)
    assert len({turn(x, d) for d in range(n)}) == n
    maps = [('$F$, Rule 7739', lambda y: step(7739, y, 2), 5),
            (r'$S^{-1}F$, Rule 14125 reflected', lambda y: turn(step(7739, y, 2), -1), 25)]
    lines = [r'\begin{tikzpicture}[x=1cm,y=1cm]']
    for k, (title, move, period) in enumerate(maps):
        left, y, back = 7.0*k, x, []
        lines.append(rf'\node[font=\small] at ({left + n*cell/2:.3f},.35) {{{title}}};')
        for t in range(steps + 1):
            if y == x:
                back.append(t)
                lines.append(rf'\fill[accent!30] ({left:.3f},{-t*cell:.3f}) rectangle'
                             rf' ({left + n*cell:.3f},{-(t+1)*cell:.3f});')
                lines.append(rf'\node[font=\tiny,anchor=east,text=accent] at'
                             rf' ({left - .05:.3f},{-(t+.5)*cell:.3f}) {{{t}}};')
            i = 0
            while i < n:
                j = i
                while j < n and y[j]:
                    j += 1
                if j > i:
                    shade = 'accent' if y == x else 'ink'
                    lines.append(rf'\fill[{shade}] ({left + i*cell:.3f},{-t*cell:.3f}) rectangle'
                                 rf' ({left + j*cell:.3f},{-(t+1)*cell:.3f});')
                i = j + 1
            y = move(y)
        assert back == list(range(0, steps + 1, period))
        lines.append(rf'\draw[ink!50,line width=.4pt] ({left:.3f},0) rectangle'
                     rf' ({left + n*cell:.3f},{-(steps+1)*cell:.3f});')
    return lines + [r'\end{tikzpicture}']


for name, lines in (('graphs', graphs()), ('drift', drift())):
    path = PAPER / f'fig-{name}.tex'
    path.write_text('% Generated by experiments/zoo/figures.py\n' + '\n'.join(lines) + '\n')
    print('Wrote', path.name)
