# Is there something smaller underneath the 24/46 twin?

Four questions about whether the Rule 24 / Rule 46 agreement is the shadow of a
smaller shared object. Everything below is finite computation, not proof. No
Lean file and no part of the paper was changed by this investigation. Scripts
live in [experiments/core](experiments/core); each states the width range it
reached and `experiments/core/wide_scan.py` reproduces
[matches.csv](experiments/zoo/matches.csv) exactly before extending it.

One question came back positive, three negative. The positive one is also the
least surprising; the most interesting answer is a negative.

## Summary

| | Question | Answer |
|---|---|---|
| 1 | Do 24 and 46 have the same minimal automaton? | Isomorphic at odd widths, not at even. Minimisation does **not** collapse the even obstruction; it preserves it and makes it 250× cheaper to see. |
| 2 | Is there a common factor system? | No compressing common factor, and no local one. But both rules **do** share an attractor, at every width including even: the one-cell shift on ring configurations whose 1s are at pairwise distance ≥ 3. |
| 3 | Is the conjugacy local? | **No cellular map of radius ≤ 3 realises any conjugacy, on any ring size.** The only local intertwiners at all are the constant map and the 2-to-1 run-boundary map. |
| 4 | Do complex rules have twins? | No. Over widths 3–20 and all 88 symmetry classes, every pair agreeing at a width ≥ 6 is either class 1/2 or additive. |

## 1. Automaton minimisation

A ring transition graph is a *one-letter* deterministic automaton: one input
symbol, no accepting set. Indistinguishability is undefined until an output is
chosen, and both obvious choices are degenerate — output nothing and every
state is indistinguishable (one state, for every rule); output the state itself
and no two states agree (minimisation is the identity). The one output
intrinsic to the *unlabelled* graph, i.e. the only thing graph isomorphism can
already see locally, is the in-degree. Moore/Hopcroft refinement from that
output computes the coarsest partition in which `x ~ y` whenever
`indegree(Fᵏx) = indegree(Fᵏy)` for every `k`. That quotient is an
isomorphism invariant, so agreement is a necessary condition for twinning, and
it compresses hard: at width 15 both rules go from 32,768 rows to **132**
states; the median over the 88 classes at width 12 is 81 states out of 4,096.

`experiments/core/run_q1.py`, widths 3–15:

```
  10/34   min  Y2/2 Y5/5 Y4/4 .2/9 Y6/6 .11/15 Y12/12 .6/21 Y20/20 .27/33 Y30/30 .12/49 Y46/46
  24/46   min  Y2/2 .6/4 Y6/6 .2/8 Y8/8 .14/14 Y18/18 .18/26 Y36/36 .44/48 Y68/68 .72/90 Y132/132
 136/160  min  Y4/4 .6/5 Y8/8 .12/9 Y16/16 .23/17 Y33/33 .48/27 Y68/68 .101/53 Y145/145 .215/87 Y312/312
  23/178  min  .2/1 Y3/3 .4/3 Y7/7 .9/5 Y13/13 .18/13 Y31/31 .38/37 Y64/64 .78/76 Y133/133 .193/188
  77/232  min  .1/2 Y3/3 .3/4 Y7/7 .5/9 Y13/13 .13/18 Y31/31 .37/38 Y64/64 .76/78 Y133/133 .188/193
```

For all five non-reversible twin pairs the minimal automata agree at exactly the
widths where the full 2ⁿ-vertex graphs agree — the script prints both rows and
they match at every width 3–15. So the parity criterion survives minimisation
unchanged. **Minimisation does not dissolve the even-width obstruction.** It
does give a much cheaper certificate against it: at width 14, Rule 24 minimises
to 72 states and Rule 46 to 90, and 72 ≠ 90 already refutes conjugacy.

Identical, or merely isomorphic? For automata with unnamed states there is no
stronger notion than isomorphism, and the quotients are isomorphic at odd
widths. The sharper question that *can* be asked here, because both rules act
on the same set of rows, is whether the two refinements induce the *same
partition of the row set*. Under the identity and under spatial reflection the
answer is no, at every width 3–13. The partitions correspond only through the
non-local `H` itself, which by construction maps blocks to blocks.

Caveat, one-sided: the invariant refutes but never proves. For the two
reversible pairs every in-degree is 1, so the quotient collapses to one or two
states and wrongly reports 15/170 and 105/150 as matching at widths where they
do not. Quantified at width 11: of the 3,828 class pairs, 43 have isomorphic
in-degree quotients and only 3 have isomorphic graphs.

## 2. A common factor

Three readings of the question. Two are negative.

**Strict** — one map φ and one dynamics G with `φ∘F₂₄ = G∘φ` and
`φ∘F₄₆' = G∘φ` (`F₄₆' = rev∘F₄₆∘rev`). This forces `φ∘F₂₄ = φ∘F₄₆'`, so the
partition must merge `F₂₄(x)` with `F₄₆'(x)` for every `x` and be a congruence.
Union–find closure (`experiments/core/quotient.py`) gives the unique *finest*
such partition, which every common factor must coarsen. The fraction of states
it keeps *grows* with the ring: 31% at width 4, 57% at width 7, 71% at width 9,
84% at width 12. So the best common factor compresses less and less as the
systems get bigger, and anything smaller is a further coarsening that discards
more. Negative, widths 3–14.

**Local** — φ a radius-1 cellwise recoding. Sweeping all 256 of them at widths
5–11 (`experiments/core/run_q2.py`):
32 factor `F₂₄`, 28 factor `F₄₆'`, and the only φ factoring both with the same
induced G is the constant map. Allowing *different* φ, ψ of the same radius with
merely *isomorphic* induced dynamics and non-trivial compression: no solutions
at all. Negative.

The run-boundary map suggested as the natural candidate does behave exactly as
the Lean decomposition predicts: `δ(x)ᵢ = xᵢ₋₁ ⊕ xᵢ` is a factor map of
`F₂₄` with induced dynamics `δ∘ends` — because `F₂₄ = ends∘δ`, so
`δ∘(ends∘δ) = (δ∘ends)∘δ`. But it is not a factor map of `F₄₆'`, whose
decomposition is `pair∘ends`, the same two letters in the other order. That
asymmetry is the whole difficulty, and it is why the composition trick gives
`G = δ∘ends` on one side and `G = ends∘pair` on the other.

**The eventual image — positive, and width-independent.** Verified on every row
at widths 3–18: `F₂₄ = ends∘δ` and `rev∘F₄₆∘rev = pair∘ends`, where
`ends(x)ᵢ = xᵢ ∧ ¬xᵢ₊₁` and `pair(x)ᵢ = xᵢ ∨ xᵢ₋₁`. Both rules reach their
eventual image `⋂ₖ Fᵏ(X)` in exactly two steps, and that image is completely
transparent:

> **core(F₂₄)** is the set of rows whose 1s are at pairwise cyclic distance ≥ 3,
> and `F₂₄` acts on it as rotation by +1.
> **core(F₄₆)** is the reflected `pair`-image of that set, and `F₄₆` acts on it
> as rotation by −1.
> The radius-1 local map `pair`, composed with reflection, is a bijection
> core(F₂₄) → core(F₄₆) conjugating the two — at **every** width 3–18, odd and
> even.

The forward half is a two-line argument. If `x` is 3-sparse with 1s at `S`, then
`δx` has 1s exactly at the disjoint adjacent pairs `{j, j+1}` for `j ∈ S`, and
`ends` of such a pair keeps only `j+1`; so `F₂₄` restricted to the 3-sparse rows
is the rotation `S ↦ S+1`, a bijection, hence 3-sparse ⊆ core. That the core is
*exactly* the 3-sparse rows is checked exhaustively to width 18, not proved.
Core sizes satisfy `a(n) = a(n−1) + a(n−3)`: 4, 5, 6, 10, 15, 21, 31, 46, 67,
98, 144, 211, 309, 453, 664, 973.

This locates the even-width obstruction precisely. `pair` is never injective on
the whole row set; it becomes injective on `F₂₄ᵏ(rows)` at `k = 1` when
`n ≡ 2 mod 4`, and only at `k = 2` when `n ≡ 0 mod 4` — the alternating row,
which is the obstruction in the Lean proof's `noAlternation`, survives one step
at those widths. At `k = 2` it works at every width. **So the conjugacy exists
on the attractor at every width; parity controls only whether it extends
backwards over the transient trees.**

Honesty about how much this proves: not much by itself. Exactly 12 of the 256
rules — three symmetry classes, representatives 2, 24 and 46 — have an attractor
isomorphic to this one at every width 3–12. The shift on 3-sparse rings is a
common attractor, not a fingerprint. What *is* specific to 24/46 is narrower and
more suggestive: among the seven twin pairs the graph-hash search found, 24/46
is the only one whose cores agree at every width. Every other pair's cores agree
at exactly the widths where their full graphs agree.

```
  10/34   Y4  .9  Y11 .16 Y29 .49 Y76 .121 Y199 .324 Y521 .841
  24/46   Y4  Y5  Y6  Y10 Y15 Y21 Y31 Y46  Y67  Y98  Y144 Y211
 136/160  Y2  .2  Y2  .2  Y2  .2  Y2  .2   Y2   .2   Y2   .2
  23/178  .2  Y8  .12 Y22 .30 Y48 .74 Y124 .200 Y326 .522 Y844
```

## 3. Is H local?

**No, at radius ≤ 3, for every ring size at once.** This is the sharpest result
here.

A radius-r block map is translation invariant, so `h∘F_a = F_b∘h` holds on every
ring if and only if it holds on the bi-infinite line, and on the line it is a
*finite* condition: each side's value at cell 0 depends only on the window
`x[−r−1 .. r+1]`, giving `2^(2r+3)` constraints on the `2^(2r+1)` unknown
truth-table bits of `h`, each constraint touching at most four bits.
Depth-first search with forced-value propagation (`experiments/core/local.py`)
decides this exactly, with no appeal to any particular width.
`experiments/core/test_local.py` checks the encoding both ways: every solution
the search reports is verified directly on rings of width 3–9, and the search is
required to find the intertwiners that do exist — the identity and both shifts
for each rule against itself, and the complement between each rule and its
complement conjugate. Reflection is not
a block map, so Rule 66 — the reflection of Rule 24 — is searched against Rule
46 as well; complementation and rotation *are* block maps and so are already
inside the search space.

| radius | `h∘F₂₄ = F₄₆∘h` | `h∘F₆₆ = F₄₆∘h` |
|---|---|---|
| 1 | constant 0 only | constant 0, and `h(x)ᵢ = xᵢ ⊕ xᵢ₊₁` |
| 2 | constant 0 only | constant 0 only |
| 3 | constant 0 only | constant 0 only |
| 4 | constant 0 only | not settled — search still running after 20 min |

The single non-constant solution is the run-boundary map, which is 2-to-1 and
therefore not a conjugacy — it is the semiconjugacy the Lean proof already uses,
showing up here as the *only* local intertwiner that exists. Both constant maps
are trivially excluded.

So the conjugacy `H` is not merely *not translation-commuting* (which the paper
already says); no translation-commuting conjugacy of radius ≤ 3 exists at all,
at any width. The classical symmetries — reflection, complement, rotation — are
all radius ≤ 1 block maps, so none of them and no composite of them with a
radius-3 recoding can produce this agreement. It is hidden from them.

Scope: translation-invariant maps only. Radius 4 is settled for `24 → 46`
(constant map only, decided in well under a second) but **not** for the
reflected case `66 → 46`, whose search was still running after twenty minutes
and was stopped; `run_q3.py --radii 4` restarts it. A conjugacy that is local
but not translation invariant is not covered at any radius.

## 4. Do complex rules ever have twins?

No, within the range reached. `experiments/core/wide_scan.py` reuses
`discover.py`'s exact signature (equal signatures iff isomorphic graphs) and
extends the scan from widths 3–16 to **3–20**, over all 88 reflection/complement
classes. The only change is that it enumerates class representatives only, since
reflection and complement are themselves graph isomorphisms; it reproduces
`matches.csv` on 3–16 before going further.

At widths 17 and 19: 10/34, 24/46, 136/160 — nothing else. At width 18:
15/170, 23/178, 77/232 — nothing else. At width 20: 15/170, 23/178, 77/232 and
105/150.

The four named rules:

- **Rule 30** agrees with 54, 110 and 122 at width 3 and at no other width to 20.
- **Rule 110** agrees with 30, 54 and 122 at width 3 and nowhere else.
- **Rule 106** agrees with 62 at width 3 and nowhere else.
- **Rule 45** agrees with 25 at width 4 and nowhere else.

Width 3 carries almost no information: there are only 8 states and just 40
distinct graphs among the 88 classes, so collisions there are expected. From
width 4 on there are 82–85 distinct graphs.

The complete list of class pairs agreeing at any width ≥ 6 anywhere in 3–20 is
10/34, 24/46, 136/160, 15/170, 23/178, 77/232 and 105/150. Pairs agreeing at a
single width ≥ 4 are 25/45 (4), 28/78 (4), 28/122 (5), 36/72 (5), 44/78 (5),
60/90 (7), 15/105 (7), 150/170 (7). Every rule in that whole list is either
Wolfram class 1 or 2, or additive: 15, 60, 90, 105, 150 and 170 are the additive
and complemented-additive rules, and 105/150 is the affine pair already in the
paper. **No non-additive chaotic rule and no class-4 rule has a structural twin
at any width from 4 to 20.**

Read carefully, the result is that complexity and twinning are mutually
exclusive in this range *except where additivity supplies the coincidence* —
Rule 90 is chaotic and has a twin at width 7 precisely because it is linear.
This says nothing about widths past 20.

## Reproducing

```sh
cd experiments/core
python3 run_q1.py                         # minimal automata, widths 3-15
python3 run_q2.py --max-width 14          # all three readings of `common factor'
python3 test_local.py && python3 run_q3.py   # local conjugacy search, radius 1-3
python3 wide_scan.py --widths 3 4 5 6 7 8 9 10 11 12 13 14 15 16   # reproduces matches.csv
python3 wide_scan.py --widths 17 18 19 20 # the extension (about an hour)
```

## What is conjectural

Stated as conjectures with their evidence range, none proved in Lean:

- **A.** `pair∘rev` conjugates the two attractors at every width. Exhaustive at
  3–18.
- **B.** core(F₂₄) is exactly the 3-sparse rows, with `F₂₄` the rotation by +1
  there. The forward inclusion is proved above; equality is exhaustive at 3–18.
  This is the piece most worth formalising, and it would be short.
- **C.** The in-degree-minimal automata of 24 and 46 are isomorphic iff n is odd.
  Exhaustive at 3–15.
- **D.** No bijective translation-commuting conjugacy exists at any radius.
  Settled for radius ≤ 3, and for radius 4 in unreflected coordinates, in each
  case for all widths simultaneously.
