# Two ways to match cellular automata on finite rings

## Rules 24 and 46

For each positive width n, there is a bijection H of the binary rows satisfying
H(F₂₄(x)) = F₄₆(H(x)) for every x **if and only if n is odd**.
The updates are synchronous with periodic boundaries. H acts on whole rows.
It need not be a permutation of the individual cells, commute with translations,
or extend to a local map on the infinite line.

[Interactive explanation](https://keithadler.github.io/lean-gct/twins.html) · [Lean source](LeanGCT/Twins.lean) · [Exact finite checker](experiments/zoo/conjugacy.py)

## What Lean checks

The theorem is `LeanGCT.Twins.match_iff_odd`. Run `sh check.sh` to rebuild and
audit it with the rest of the library. The proof uses no graph hashes.

1. In reflected coordinates Rule 46 marks the ends of runs, then expands each
   marker into a pair. Rule 24 marks run ends in the row of adjacent differences.
   On isolated markers the pairing intertwines the updates. Two different
   isolated rows with identical pairs would have to alternate all the way
   around the ring, which is impossible at odd width.
2. To compare parent counts, first prescribe only a set of required markers.
   Each requirement fixes two adjacent bits of the difference row. If a
   position is free, keep the original bit at that cut and take differences
   elsewhere. This is invertible by walking around the ring. If every position
   is covered, satisfying the requirements would force alternation.
3. Inclusion–exclusion gives equal counts for each exact output. Subtract the
   matched parents within the isolated and paired sets. Match the remaining
   parents separately in each fiber. Finite choice gives a global bijection.
4. At even width the all-off fixed point of Rule 24 has at least three distinct
   parents. Its image under any conjugacy must be the unique fixed point of
   Rule 46, which has only two parents. The interactive explanation displays
   all four Rule 24 parents.

The browser explains the counts using run lengths. Its choice of integer
order for matching the leftover rows is one implementation. Lean proves
existence independently of the browser and Python implementations.

## A single matching for many updates

Let f and g label states of a finite set X. Suppose the same number of
states receive each label under f and g. Let P be a subset on which a
prescribed map B is injective and satisfies g(B(x)) = f(x). Within each
label, remove the prescribed pairs and arbitrarily match the remaining
states. The resulting bijection H agrees with B on P and g(H(x)) = f(x)
everywhere. Consequently, for **every** map T taking the labels of f into P,

    H(T(f(x))) = B(T(g(H(x)))).

This is [Fiber.simultaneous](LeanGCT/Fiber.lean). The quantifier order matters.
Choose H once and then choose T independently at each step. The hypotheses
are a sufficient condition for this construction, not a classification of
all possible conjugacies.

For 24 and 46, use the isolated rows as P, and work in reflected coordinates
on the second ring. Take T to rotate the markers by k cells. In the original
coordinates the two rotations have opposite signs. Even if k changes between
steps the same bijection works, as shown by [oddDrift](LeanGCT/Twins.lean).
This does not assert that H commutes with rotations on arbitrary inputs.

## Rules 105 and 150

For any XOR-linear update A, compare it to F(x) = A(x) XOR b for a fixed row b.
They are conjugate exactly when F has a fixed point. Necessity follows
because A fixes zero. If F(m) = m, translating by m is its own inverse and

    F(x XOR m) = A(x) XOR A(m) XOR b = A(x) XOR m.

Rule 150 takes the XOR of three neighbouring bits. Rule 105 complements
that result. A fixed point of 105 therefore requires opposite bits two
positions apart. Each such row repeats after four positions and has least
period four. Conversely 0011 repeated closes up at every multiple of four.
This proves the full criterion even when the rules are not reversible.

[Interactive mask](https://keithadler.github.io/lean-gct/four.html) · [Lean theorem and rule-number checks](LeanGCT/AffineTwins.lean)

## Exact finite search

The [search](experiments/zoo/discover.py) enumerates all 256 rules at every
width from 3 to 16, including every input row. Remove indegree-zero vertices
successively and record each rooted tree by the sorted tuple of its children's
types. Assign identical tuples the same identifier across all rules at that
width. A component is a directed cycle of these trees, so choose the least
cyclic rotation of its sequence of types. Sort the components. Two signatures
agree exactly when the graphs are isomorphic. Full tuple comparisons resolve
dictionary collisions. Cycle reversal is not allowed.

The [CSV](experiments/zoo/matches.csv) lists pairs of distinct symmetry-class
representatives that agree at least once. A 1 denotes an exact match. Of 3,828
possible pairs, 88 match at least once and 7 match more than once.

| Widths in this scan | Pairs with more than one match |
|---|---|
| Odd | 10/34, 24/46, 136/160 |
| Even | 15/170, 23/178, 77/232 |
| Divisible by four | 105/150 |

The search compares complete dynamics including rotations. The zoo also
shows some relations only up to a slide. The table describes the finite
sample and makes no assertion about other widths without a separate proof.
All 53,592 pair-width comparisons agree with the existing C program.

Run from the repository root with Python 3.

```sh
python3 experiments/zoo/discover.py
python3 experiments/zoo/discover.py --pair 105 150
python3 experiments/zoo/test_discover.py
```

The regression tests independently enumerate every permutation of every map
on up to four points, compare least rotations against brute force, and check
the mask directly on every row at widths 3 through 16.

## Prior work and scope of the search

I searched for the rule numbers together and for isomorphism, conjugacy,
equivalence, periodic boundaries, and finite state-transition graphs in web
and arXiv searches. Relevant comparisons include the following.

- Ian Coleman studies finite state diagrams and equivalence empirically at
  width eight. [Finite-Width Elementary Cellular Automata](https://www.whitman.edu/documents/Academics/Mathematics/SeniorProject_IanColeman.pdf)
- Vicky Vikrant, Kamalika Bhattacharjee and Sukanya Mukherjee study
  isomorphisms of configuration transition diagrams. Their experiments on
  reversible rules and classification via cell-state permutations have a
  different scope from the full-row matching here. [Isomorphic Classification of First Degree Cellular Automata](https://content.wolfram.com/sites/13/2025/04/34-1-4.pdf)
- Juan Carlos López Gonzalez lists Rule 24 in group 21 and Rule 46 in group
  40. Group 53 includes both 105 and 150. [Isomorphism in elementary cellular automatas](https://www.researchgate.net/publication/327059878_Isomorphism_in_elementary_cellular_automatas)
- Section 4 and Table 37 of [Vikrant et al.](https://content.wolfram.com/sites/13/2025/04/34-1-4.pdf)
  explicitly put 105 and 150 together for four cells with periodic boundaries.
  That finite instance has prior art. Complemented linear systems have also
  been studied in [Analysis of complemented CA derived from linear hybrid group CA](https://www.sciencedirect.com/science/article/pii/S0898122107000314).

The follow-up search included the reflection and complement families
{24, 66, 189, 231} and {46, 116, 139, 209}, configuration transition diagrams,
and complemented additive rules. I did not locate an earlier statement of
the exact 24/46 parity criterion in
the material reviewed. A general theorem stated using different terminology
or equivalent rule numbers could include this case. No priority is claimed.
