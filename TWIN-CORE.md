# Is there something smaller underneath the 24/46 twin?

Four questions about whether the Rule 24 / Rule 46 agreement is the shadow of a
smaller shared object. Everything below is finite computation, not proof. No
Lean file and no part of the paper was changed by this investigation. Scripts
live in [experiments/core](experiments/core); each states the width range it
reached and `experiments/core/wide_scan.py` reproduces
[matches.csv](experiments/zoo/matches.csv) exactly before extending it.

One question came back positive, three negative. The positive one says the
twin is an instance of the classical `u∘v` / `v∘u` relation, which explains the
parity criterion, the reflection in the Lean proof and the paper's spectral
grouping all at once. Among the negatives, question 3 is the interesting one.

A correction to an earlier version of this file: question 2 was first written up
as a negative. That was my error, not a property of the rules — I had checked
whether the induced dynamics of a recoding matched *another recoding's* induced
dynamics, and never whether it was an elementary rule in its own right. The
lead to look again came from the sibling session that noticed the spectral
group {2, 24, 46}.

## Summary

| | Question | Answer |
|---|---|---|
| 1 | Do 24 and 46 have the same minimal automaton? | Isomorphic at odd widths, not at even. Minimisation does **not** collapse the even obstruction; it preserves it and makes it 250× cheaper to see. |
| 2 | Is there a common structure? | **Yes, exact, and proved in Lean for every width.** `F₂₄ = ends∘delta` and `rev∘F₄₆∘rev = delta∘ends`: the two rules are the two composition orders of one pair of radius-1 local maps, so each map intertwines the two rules (neither map is onto, so this is not a factor relation between the full systems). Among the seven twin pairs only 24/46 factors this way. It holds at every width, so it does *not* explain the odd-only criterion. |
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

**Local, first pass — wrong.** Sweeping all 256 radius-1 cellwise recodings as
φ at widths 5–11 (`experiments/core/run_q2.py`): 32 factor `F₂₄`, 28 factor
`F₄₆'`, and the only φ factoring both with the *same* induced G is the constant
map. I first recorded that as a negative. It is a negative only for the
question as posed, and the question as posed was the wrong one: I never asked
whether the induced dynamics G was *itself an elementary rule*. It is, and that
is the whole answer.

**The composition-order relation — the actual answer.** Write

```
delta(x)_i = x_{i-1} xor x_i        ends(x)_i = x_i and not x_{i+1}
```

Both are radius-1 local maps. Then:

> **F₂₄ = ends ∘ delta** and **F₄₆' = delta ∘ ends**, where `F₄₆' = rev∘F₄₆∘rev`.

**This is a theorem for every n ≥ 3, not a measured range.** `delta` reads the
window `(xᵢ₋₁, xᵢ)` and `ends` reads `(xᵢ, xᵢ₊₁)`, so each composition reads
only `(xᵢ₋₁, xᵢ, xᵢ₊₁)` and is itself an elementary rule — the two 2-cell
windows overlap, so the composite does not widen to radius 2 as a composition of
two radius-1 maps generally would. Agreement of two elementary rules is then
decided by their eight-entry truth tables, so checking the eight neighbourhoods
settles the identity at every width at once; no induction on `n` is involved.
The Lean proofs below have exactly that shape — `funext` on the cell, then a
case split on three bits — and are therefore stated for every `n`. The sweep of
widths 3–18 in `experiments/core/semiconj.py` is confirmation, not the evidence.

The two rules are the two composition orders of one and the same pair of local
maps. Everything follows by associativity:

```
delta . F24  = delta . ends . delta = F46' . delta      (delta is 2-to-1)
ends  . F46' = ends . delta . ends  = F24  . ends       (ends is onto the sparse rows)
```

So the two letters themselves intertwine the two rules, one in each direction.
They are not factor maps between the full systems, because neither is onto: an
onto map between finite sets of equal size would be a bijection, and the graphs
are not isomorphic at even widths. `delta`'s image is exactly the even-weight rows, which are
`F₄₆'`-invariant and contain the whole of `core(F₄₆)`, so the recurrent dynamics
of Rule 46 lies in a genuine quotient of Rule 24, namely `F₄₆'` on the
even-weight rows.

**What this does and does not explain.** Read plainly: the factorisation holds
at *every* width, even widths included, so it cannot by itself be the reason for
the odd-only isomorphism — anything true at every width cannot distinguish the
parities. It explains why Rules 24 and 46 are related at all, why they share a
Koopman spectrum, and why a spatial reflection turns up in the proof. The
odd/even split still rests entirely on the parent-count argument already in the
Lean development: at even width the all-off fixed point has at least three
parents under Rule 24 and exactly two under Rule 46 (`evenObstruction`,
`dark46`), and the odd case on the matching construction. A reader who takes the
factorisation as the reason for the parity criterion has it wrong.

The identity `delta ∘ ends = F₁₁₆` is a truth-table computation, three lines:
`(delta∘ends)(x)ᵢ = (xᵢ₋₁ ∧ ¬xᵢ) ⊕ (xᵢ ∧ ¬xᵢ₊₁)`, which is 1 exactly on the
windows 010, 100, 101 and 110, i.e. `4 + 16 + 32 + 64 = 116`. And `F₁₁₆` is
`F₄₆` conjugated by reflection — checked directly at widths 3–14, and the only
one of the three symmetries that works. This is why the Lean proof needs a
spatial reflection and why it works from run boundaries: the reflection is the
difference between `delta∘ends` and `ends∘delta`, and the run boundaries *are*
`delta` and `ends`.

The Lean file's `pair(x)ᵢ = xᵢ ∨ xᵢ₋₁` and `delta` agree on the sparse rows —
on an isolated 1 at `i` both produce the pair `{i, i+1}` — so
`TWINS.md`'s `F₄₆' = pair∘ends` and the identity above are the same statement.
Using `delta` on both sides is what makes it a composition order rather than a
coincidence of two different maps.

This also explains the paper's own spectral theorem. For linear operators,
`AB` and `BA` have the same spectrum away from zero; applied to the Koopman
operators of `u∘v` and `v∘u` that is exactly why Rules 24 and 46 land in the
same spectral group. It does **not** explain Rule 2's membership in that group
— see below.

**Exactly what is new, and what was already in the paper.** The paper's proof
of its spectral theorem already said *"Rule 24 has its image in $U$, where it
equals $EP$, and Rule 46 is $PE$ after reflection. Lemma 4(i) applies to each
pair"*, its "Shifts" paragraph already identified the recurrent rows of Rules 2
and 24 as the wide rows carrying a shift, and it already concluded that the two
graphs *"have the same loops at every size"* and *"at even sizes they differ
only in their transient rows"*. Its Lemma `swap`(i) **is** the `AB`/`BA`
relation. So the composition framing, the attractor, the reason Rule 2 joins the
spectral group, and the loops-versus-trees split were all there, and I reported
several of them as new when they were not.

The additions are four, and no more:

1. The paper's identity is restricted — Rule 24 equals `EP` *on its image in
   `U`*. The identities here are **global**, on every row, which is what makes
   "one pair of maps in two orders" a statement about the rules themselves
   rather than about their recurrent parts.
2. The two global intertwining maps, `Δf = gΔ` and `Eg = fE`, holding everywhere
   rather than on loops.
3. `delta ∘ ends` is Rule 116, which is Rule 46 under reflection **and under
   none of the other three transformations** — which is where the reflection in
   the odd-width lemma comes from.
4. The Lean formalisation.

**Proved in Lean.** One duplication to own: `rev_rev` already existed in
`LeanGCT/Spectra.lean`, and the copy added to `Twins.lean` is a second one.
`Twins` cannot import `Spectra`, so the new copy has to live where it is;
removing the older one breaks three downstream proofs that are sensitive to
which version `simp` picks, so both stay.

`LeanGCT/Twins.lean` now carries the identity, beside
`local24` and `local46` and using the same `delta`, `ends`, `pair` and `Sparse`:
`local116` (`rule116 x = delta (ends x)`), `code116` (it really is Wolfram 116),
`pairDelta` (`pair` and `delta` agree on a sparse row, which is what reconciles
this with `TWINS.md`'s `pair∘ends`), `reflect116`
(`rule116 x = rev (rule46 (rev x))`), the two semiconjugacies `delta_semiconj`
and `ends_semiconj`, and `composition_orders` stating both halves in Wolfram
numbering. No new machinery and no `sorry`; `sh check.sh` audits it with the
rest of the library.

**Prior work.** Writing one system as `u∘v` and the other as `v∘u` is the shape
of Williams' *elementary strong shift equivalence* (1973): for nonnegative
integer matrices, `A = RS` and `B = SR`, with chains of such steps
characterising conjugacy of shifts of finite type. The resemblance is in the
algebra, not the theorem — here `u` and `v` are local maps on a finite ring
rather than matrices, it is a single step rather than a chain, and it yields no
conjugacy at all, because `delta` is two-to-one. The spectral consequence is
likewise standard: `AB` and `BA` share their spectrum away from zero.

The notion of factoring an elementary rule into two elementary rules is also not
new. Castillo-Ramírez and Magaña-Chávez, *A study on the composition of
elementary cellular automata* (arXiv:2305.02947), define exactly this —
an "ECA factorization" of `X` is a pair `(Y, Z)` with `X = Y∘Z` — prove that
equivalent rules have equally many factorizations, and tabulate counts per
equivalence class. I did not verify their appendix tables, and I did not find
the factorization `24 = 68 ∘ 60` stated there, nor any treatment of `u∘v`
against `v∘u`; but the framework is theirs, and anyone writing this up should
cite it rather than present ECA factorization as new.

**It does not generalise to the other twin pairs.** `experiments/core/factorize.py`
enumerates all 65,536 ordered pairs of radius-1 cellwise maps, keeps the 4,128
whose composite is itself an elementary rule, and then asks which twin pairs
`(a, b)` have `F_a = u∘v` with some member of `b`'s symmetry family equal to
`v∘u`. Only 24/46 does. 10/34, 136/160, 15/170, 23/178, 77/232 and 105/150 all
come back empty. The canonical factorization is `u = ends = rule 68`,
`v = delta = rule 60`, which the search finds along with five other pairs that
agree with it on the relevant images.

Restricted to the radius-1 recodings whose target rule is *pinned* (a φ with a
small image satisfies the identity for many rules at once and says nothing), the
only non-trivial semiconjugacy out of Rule 24 is `delta → Rule 116`, with its
complement `¬delta → Rule 209`; both targets are in Rule 46's symmetry class.
Out of Rule 46 and out of Rule 2 there is no non-trivial pinned semiconjugacy to
any other class at all.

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

Honesty about how much the attractor alone proves: not much. Exactly 12 of the
256 rules — three symmetry classes, representatives 2, 24 and 46 — have an
attractor isomorphic to this one at every width 3–12. The shift on 3-sparse
rings is a common attractor, not a fingerprint. What *is* specific to 24/46 is
narrower: among the seven twin pairs the graph-hash search found, 24/46 is the
only one whose cores agree at every width. Every other pair's cores agree at
exactly the widths where their full graphs agree.

```
  10/34   Y4  .9  Y11 .16 Y29 .49 Y76 .121 Y199 .324 Y521 .841
  24/46   Y4  Y5  Y6  Y10 Y15 Y21 Y31 Y46  Y67  Y98  Y144 Y211
 136/160  Y2  .2  Y2  .2  Y2  .2  Y2  .2   Y2   .2   Y2   .2
  23/178  .2  Y8  .12 Y22 .30 Y48 .74 Y124 .200 Y326 .522 Y844
```

### Rule 2 and the spectral triple

The paper's `spectra` theorem puts {2, 24, 46} in one group, the only triple
among its ten groups. Two things explain the triple, and they are not the same
thing.

Equal Koopman spectra with multiplicity is equal *loop* structure, and loops are
exactly what the attractor computation above measures: all three classes have
the same attractor at every width 3–12, namely the shift on the 3-sparse rows.
That is why they are spectrally equal, and it is also why the spectral
classification drops 88 classes to 77 — the transient trees are discarded.

What Rule 2 does *not* have is the composition-order relation. Among the
radius-1 recodings with a pinned target rule, Rule 24 has `delta → Rule 116` and
`¬delta → Rule 209`, both in Rule 46's class; Rule 2 has nothing outside its own
class, and no recoding carries `F₂` to Rule 24's or Rule 46's class. Nor does
Rule 2 appear in any twin pair under the full-graph comparison — `matches.csv`
has it only against Rule 40, at width 3. So it sits with the twins on the loops
and parts company on the trees, which is a concrete reading of the 88/77 gap for
this family: what the trees carry here is precisely the factorisation
`ends∘delta` versus `delta∘ends`.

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

## The paper

`paper/Two-Rings-Suffice.tex` now carries a sharpened Swaps sentence, Remark 13
after it, a Williams credit on Lemma `swap`, two bibliography entries, and a
`remark` theorem environment in the preamble (none existed). It compiles clean
with `tectonic`: no errors, no undefined references, no over- or underfull
boxes.

One cosmetic cost worth knowing before submission: the paper goes from 12 pages
to 14, and page 10 of the new version is about half empty, because the added
text pushes the unbreakable module table in Section 8 onto the following page.
The content is right; the layout is looser than it was. Tightening Remark 12 —
moving the enumeration of the six non-factoring pairs and the Lean lemma names
out of it — would most likely recover a page and close the gap.

## Reproducing

```sh
cd experiments/core
python3 run_q1.py                         # minimal automata, widths 3-15
python3 run_q2.py --max-width 14          # attractor, congruence, and the first-pass sweep
python3 semiconj.py                       # the composition-order identity and pinned semiconjugacies
python3 test_local.py && python3 run_q3.py   # local conjugacy search, radius 1-3
python3 wide_scan.py --widths 3 4 5 6 7 8 9 10 11 12 13 14 15 16   # reproduces matches.csv
python3 wide_scan.py --widths 17 18 19 20 # the extension (about an hour)
```

## What is conjectural

Stated as conjectures with their evidence range, none proved in Lean:

- ~~**A.** `pair∘rev` conjugates the two attractors at every width.~~ **Already
  a Lean theorem before I started**, as `LeanGCT.Classification.Spectra.p24_46`
  (`Loops n 24 46`, every width, via `sparse24` and `intertwine`), with
  `p2_24` doing the same for Rule 2. I listed it as a conjecture without
  checking `Spectra.lean`. My exhaustive sweep at 3–18 was redundant.
- ~~**A′.** `F₂₄ = ends∘delta` and `F₄₆' = delta∘ends`.~~ **Proved in Lean**
  for every width, as `composition_orders` in `LeanGCT/Twins.lean`.
- **B.** core(F₂₄) is exactly the 3-sparse rows, with `F₂₄` the rotation by +1
  there. The forward inclusion is proved above; equality is exhaustive at 3–18.
  This is the piece most worth formalising, and it would be short.
- **C.** The in-degree-minimal automata of 24 and 46 are isomorphic iff n is odd.
  Exhaustive at 3–15.
- **D.** No bijective translation-commuting conjugacy exists at any radius.
  Settled for radius ≤ 3, and for radius 4 in unreflected coordinates, in each
  case for all widths simultaneously.

## 5. Where the other twin pairs come from, and where 24/46 sits

Asked after the fact: the other pairs match too, so what is their reason?
It is not the composition-order mechanism. Every one of them turns out to be a
published equivalence, and 24/46 turns out to be the only one that is not.

**The scaling mechanism, for 10/34 and 136/160.** Write the four rules out:

| rule | local map | the two cells it reads |
|---|---|---|
| 136 | `x_i ∧ x_{i+1}` | distance 1 |
| 160 | `x_{i-1} ∧ x_{i+1}` | distance 2 |
| 34 | `¬x_i ∧ x_{i+1}` | distance 1 |
| 10 | `¬x_{i-1} ∧ x_{i+1}` | distance 2 |

Each pair is one local map reading cells one apart and the same map reading
cells two apart. Renumbering the ring by `i ↦ ci` is a bijection of `ℤ/n`
exactly when `gcd(c,n)=1`, and it turns distance 2 into distance 1 when
`2c ≡ 1`, which needs `n` odd. At even `n` the step-2 cycle splits the ring
into two cycles of `n/2` and the renumbering does not exist. That is the
odd-width criterion for these two pairs, and it has nothing to do with Rules
24 and 46.

Scaling spreads the neighbourhood, so the renumbering is a conjugacy only up
to a rotation. The statement that holds is in two steps, both exhaustive over
every row:

1. `H ∘ F_a = R^k ∘ F_b ∘ H` with `H(x)_i = x_{ci+b}`, at every odd width
   3–15 and at no even width. For 136/160 `k = -1`; for 10/34 `k = (n-1)/2`.
2. `graph(R^k ∘ F_b) = graph(F_b)` for that `k`, again at every odd width
   3–15 and no even one.

Together these give the isomorphism. Step 2 is an observation, not something
I derived. `experiments/core/scaling.py` prints both rows.

**This is prior work.** Schaller and Svozil, *Irreducible Rules and
Equivalence Classes of One-dimensional Cellular Automata*, arXiv:2512.08117
(December 2025), introduce exactly this as a *scaling operator* on global
maps and use it to cut Wolfram's 88 classes to 81. Read from the arXiv LaTeX
source, their merged classes are

```
A_3 = {10,80,175,245}   A_6 = {34,48,187,243}    C_1 = A_3 ∪ A_4 ∪ A_6
A_10 = {136,192,238,252} A_11 = {160,250}        C_4 = A_10 ∪ A_11
```

so both of our pairs are theirs. I found this independently and it is not
new. What is not in their paper is the ring: they work on an infinite
lattice throughout, and never state the `gcd` condition or the odd-width
consequence. That is the only part of this subsection that is ours, and it
is a routine consequence of their operator.

**Every other pair is also published.** From the same source, Epperlein
classified the elementary rules up to topological conjugacy and showed that
beyond permutation and reflection the only further conjugate pairs are

```
([15],[170])   ([23],[178])   ([77],[232])
```

conjugated by the alternating mask `ϑ(x)_i = c·x_i` on odd `i`, `x_i` on
even `i` — the paper's own even-width construction — together with
`[90] ~ [105] ~ [150]` from Kurka.

**24 and 46 appear nowhere in that paper.** Checked by grep against the
arXiv source, not inferred: the only `24` in it is a table entry and there is
no `46` at all. The pair is in none of the scaling merges `C_1…C_6`, none of
the conjugacy merges `D_1…D_4`, and none of the combined classes `E_1…E_7`.

| pair | widths | mechanism | where it is published |
|---|---|---|---|
| 10/34 | odd | index scaling | Schaller–Svozil `C_1` |
| 136/160 | odd | index scaling | Schaller–Svozil `C_4` |
| 15/170 | even | alternating mask | Epperlein `D_1` |
| 23/178 | even | alternating mask | Epperlein `D_3` |
| 77/232 | even | alternating mask | Epperlein `D_2` |
| 105/150 | 4 \| n | additive | Kurka `D_4` |
| **24/46** | **odd** | **composition order** | **nowhere** |

**Why Question 3 had to come back negative.** Epperlein's theorem says that
apart from his three pairs and Kurka's triple there are *no other*
topological conjugacies between elementary rules. A bijective
translation-invariant block map is a sliding-block conjugacy, hence a
topological conjugacy. So no such map can carry Rule 24 to Rule 46 at *any*
radius, and the radius 1, 2, 3 searches were confirming a published theorem
rather than probing an open question. The radius-4 run was stopped for the
same reason; `run_q3.py --radii 4` still restarts it if anyone wants the
independent check.

This also sharpens what the 24/46 result is. The two rules are not
topologically conjugate as infinite-lattice systems — Epperlein rules it
out — so the isomorphism of their ring graphs at odd widths is not the
restriction of anything on the line. It is a genuinely finite phenomenon,
which is consistent with its being invisible to a classification carried out
on `{0,1}^ℤ`.

**Caveat on how far this was checked.** The pair table above rests on
Schaller–Svozil's and Epperlein's classifications, which I read but did not
re-derive. What I verified myself is the scaling conjugacy and the graph
isomorphisms, exhaustively over every row at widths 3–15.

## 6. Running the mechanism forwards

Asked whether the composition trick is a shortcut to more pairs. It is not,
and the shape of the failure is worth recording.

`experiments/core/compose.py` takes every ordered pair `(u,v)` of the 256
elementary maps, keeps those where **both** `u∘v` and `v∘u` are again
elementary, forms `a = u∘v` and `b = v∘u`, and asks whether `a` and `b` have
isomorphic ring graphs. (`factorize.py` asked the opposite question — does a
known twin factor — and counted 4128 pairs whose composite is elementary in
one order. Requiring both orders leaves 2652.)

The construction produces exactly seven class pairs with the two sides
different:

```
0/8      1/19     2/46     4/12     18/126     24/46     36/72
```

Two of them are ever isomorphic. 36/72 agrees at width 5 and nowhere else, an
accident of the kind Theorem `allwidths` is about. **24/46 is the only one
isomorphic at every odd width.** So the mechanism does not generate a family;
among the elementary rules it generates exactly one twin.

**Those seven pairs are not arbitrary.** Compare them with the ten spectral
groups of Theorem `spectra`:

```
{0,8} {1,19} {2,24,46} {4,12} {18,126} {36,72} {128,136} {130,152} {132,140} {162,168}
```

Every one of the seven sits inside one of those groups, and together they
cover seven of the eleven `Loops` theorems in `LeanGCT/Spectra.lean`:
`p0_8`, `p1_19`, `p2_24`, `p4_12`, `p18_126`, `p24_46`, `p36_72`. This is
Lemma `swap`(i) doing the work — `u∘v` and `v∘u` share their nonzero spectrum,
so the construction cannot help but land inside a spectral group.

The four it misses are `p128_136`, `p130_152`, `p132_140` and `p162_168`.
Those are proved in `Spectra.lean` by other arguments. I guessed the reason was
that the paper's own form of the swap applies on an invariant subset (`EP` on
`U`) rather than on every row, where my enumeration demands a globally
elementary composite. **That guess is wrong.** `experiments/core/restricted.py`
asks the weaker question — is there any pair of elementary maps `u`, `v`, with
the composite taken as a ring map and not required to be elementary, such that
`u∘v = F_a` on the image of `F_a` and `v∘u = F_b'` on the image of `F_b'` for
some `b'` in `b`'s class — and the answer for all four is no:

```
128/136  n=5:48 n=7:0 n=9:0   surviving every width: 0
130/152  n=5:0  n=7:0 n=9:0   surviving every width: 0
132/140  n=5:0  n=7:0 n=9:0   surviving every width: 0
162/168  n=5:0  n=7:0 n=9:0   surviving every width: 0
 24/46   n=5:82 n=7:82 n=9:82 surviving every width: 82
```

24/46 is the control and behaves as it should; 128/136's 48 solutions at width
5 are gone by width 7. So those four spectral pairs are not factorizations in
even the weakest sense, and their equal spectra come from somewhere else
entirely. The composition mechanism accounts for exactly seven of the eleven,
and not for the rest.

**What this says about 24/46.** Sharing a spectrum is sharing the loops. All
seven pairs do that, by construction. Only 24/46 also matches on the trees,
and only at odd widths. So the composition identity explains why the two rules
have the same loops at every width — which the paper already knew — and leaves
the odd-width tree agreement exactly where Lemma `odd` left it: the parent
counts, not the factorization. Running the mechanism forwards confirms the
limit I stated in section 2 rather than escaping it.
