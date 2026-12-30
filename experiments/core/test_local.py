"""Self-test for local.py: the search must find intertwiners that exist."""
from common import step, table, rev
from local import solve, apply_block


def ring_check(h, a, b, r, widths=(3, 4, 5, 6, 7, 8, 9)):
    """h . F_a = F_b . h really holds on rings, as the window encoding claims."""
    for n in widths:
        for x in range(1 << n):
            assert apply_block(h, step(a, x, n), n, r) == step(b, apply_block(h, x, n, r), n), \
                (a, b, r, n, x)


def main():
    # 1. every solution the search reports really is an intertwiner on rings
    for r in (1, 2):
        for a, b in ((24, 46), (66, 46), (24, 24), (90, 90), (110, 110)):
            for h in solve(a, b, r):
                ring_check(h, a, b, r)
    print("every reported solution verified directly on rings of width 3..9")

    # 2. known intertwiners must be found.  identity and complement commute with
    #    every rule's own dynamics up to the complement-conjugate rule; the shift
    #    commutes with every rule.
    ident = tuple((w >> 1) & 1 for w in range(8))          # h(x)_i = x_i
    shift = tuple((w >> 0) & 1 for w in range(8))          # h(x)_i = x_{i-1}
    shift2 = tuple((w >> 2) & 1 for w in range(8))         # h(x)_i = x_{i+1}
    for rule in (24, 46, 30, 110, 90, 184):
        found = set(solve(rule, rule, 1))
        for name, h in (('identity', ident), ('shift', shift), ('shift back', shift2)):
            assert h in found, (rule, name)
    print("identity and both shifts are found for every rule tested")

    # 3. a rule and its complement-conjugate are intertwined by the complement,
    #    which is the radius-0 block map; check the search sees it at radius 1.
    def complement_rule(r):
        return sum((1 - (r >> (7 - i) & 1)) << i for i in range(8))
    comp = tuple(1 - ((w >> 1) & 1) for w in range(8))
    for rule in (24, 46, 30, 110):
        assert comp in set(solve(rule, complement_rule(rule), 1)), rule
    print("the complement is found between each rule and its complement conjugate")

    # 4. the search must return nothing spurious where nothing exists:
    #    a surjective rule cannot be the image of a non-constant intertwiner
    #    from a rule with a different fixed-point count -- spot check sizes.
    assert solve(24, 46, 1) == [(0,) * 8]
    print("24 -> 46 at radius 1 is exactly the constant map")


if __name__ == '__main__':
    main()
