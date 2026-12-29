# Two rings classify all 256 elementary cellular automata

[Paper (PDF)](https://keithadler.github.io/lean-gct/Two-Rings-Suffice.pdf) · [Compare two rules](https://keithadler.github.io/lean-gct/classify.html) · [Download the 256-row table](docs/classification.csv) · [Lean proof](LeanGCT/Classification.lean)

**Theorem.** Two elementary rules have isomorphic directed state graphs at
every positive ring size if and only if their graphs are isomorphic at both
sizes 3 and 4. No single ring size suffices. The resulting partition has
exactly **88 classes**.

A state is a binary row with periodic boundaries. Every cell updates
synchronously from its left neighbour, itself and its right neighbour.
For a rule r and width n, each of the 2ⁿ states x has one outgoing edge to
Fᵣ(x). A match means a bijection H on all states with H(Fᵣ(x)) = Fₛ(H(x)).
H can depend on n and can rearrange whole states arbitrarily. Times, edge
directions and all transient branches are preserved. A shift applied at
every step is not automatically allowed.

## Four integers suffice

Let C(F) count ordered pairs (x,y) with F(x) = F(y), including x = y.
Equivalently, sum the squares of the numbers of parents at all vertices.
Write Fix(F) for the number of fixed points.

| Width | First measurement | Second measurement |
|---|---|---|
| 3 | Fix(F³), including any fixed points of F | C(F) |
| 4 | Fix(F) | C(F) |

Every graph isomorphism preserves these measurements. For example, the
bijection takes a pair with equal outputs to another pair with equal outputs,
and its inverse gives the reverse correspondence. The same bijection
intertwines all iterates.

| Rule | Fix(F³) at 3 | C at 3 | Fix(F) at 4 | C at 4 |
|---|---:|---:|---:|---:|
| 24 | 4 | 16 | 1 | 40 |
| 46 | 4 | 16 | 1 | 44 |
| 30 | 1 | 16 | 3 | 26 |
| 86 | 1 | 16 | 3 | 26 |

The four-cell collision count separates 24 and 46 even though they match on
every odd ring. Rules 30 and 86 share a signature. Reflecting the ring matches
their updates at every width.

## Why equal signatures really imply equivalence

A proposed decoder takes only the four counts and returns a representative.
Lean verifies all 256 inputs. For each one it checks the eight neighbourhoods
for a symmetry relating the input to that representative. The possible
operations are reflection, swapping the binary labels on both input and
output, their composition and the identity.

Those local identities give actual bijections at every width. Thus equal
signatures imply the same representative and hence a matching via that
representative. Conversely, a match at widths 3 and 4 forces equal signatures.
The proof also checks the list of representatives is duplicate-free and
each represents itself. The table contains 8 singletons, 36 pairs and
44 groups of four.

The familiar 88 symmetry classes are the starting point. The additional
question here is whether arbitrary state bijections, chosen independently
at each width, can merge any of them across **all** widths. They cannot.
We make no claim of historical priority.

## Why one width cannot suffice

* Every odd width merges 24 and 46. They differ at width four.
* Every even width merges 15 and 240. Flipping alternating bits converts
  the complemented left shift into the left shift. At width three, all
  eight states of 240 return after three steps and none of 15 do.

These two counterexamples cover every positive width, even if one were
allowed to choose a very large ring. See [Minimal.lean](LeanGCT/Minimal.lean).

## Individual widths

For a given positive n, [WidthCheck.lean](LeanGCT/WidthCheck.lean) gives
a sound and complete decision procedure. It builds a partial correspondence,
discarding choices that disagree on equality or directed edges. A completed
correspondence is injective on a finite set and hence bijective. Conversely
a genuine isomorphism always supplies an admissible next choice.

The reference search can take factorial time in 2ⁿ. The browser's width
strip uses a separate [Python graph algorithm](experiments/zoo/discover.py)
for widths 3–16. The Lean decision theorem does not certify that program.
The result gives a uniform partition and a decision algorithm, without a
closed-form description of all exceptional widths for every pair.
See the [pair-specific theorems and literature notes](TWINS.md).

## Reproduce

Run from the repository root with the pinned Lean toolchain.

```sh
python3 experiments/zoo/classify.py
sh check.sh
```

The audit includes the following declarations in LeanGCT.Classification.

| Declaration | Result |
|---|---|
| two_widths | Testing 3 and 4 suffices |
| classification | Equality of representatives is necessary and sufficient |
| exactly_88 | Cardinality of the set of representatives |
| one_width_never_suffices | A separating counterexample for every single width |
| atWidth_iff | Correctness of the finite-width search |

[CheckClassification.lean](scripts/CheckClassification.lean) parses the public
CSV and asks the kernel to compare every numeric row with the proof definitions.
The browser renderer is separate. [Dark.lean](LeanGCT/Dark.lean) verifies
the all-off behaviour of rules 0, 60, 90 and 128, including the all-on
exception for Rule 128.
