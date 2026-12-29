# Loop lengths and Koopman spectra give exactly 77 classes

**Theorem.** Consider the 88 classes of elementary rules on rings of n cells, for all n ≥ 1. Two rules have equal Koopman spectra with multiplicities at every n if and only if they are in the same class or their least representatives lie in one of these groups:

{0, 8}, {1, 19}, {2, 24, 46}, {4, 12}, {18, 126}, {36, 72}, {128, 136}, {130, 152}, {132, 140}, {162, 168}.

So there are exactly 77 spectral classes, and sizes 1 through 5 already separate them.

This is a proof by hand with two small finite computations. It is not formalized in Lean. [spectra_proof.py](experiments/zoo/spectra_proof.py) does both computations and tests every other step on small rings.

## Reduction to loops

The matrix of F on the 2ⁿ rows has characteristic polynomial zᵗ ∏(z^L − 1), with one factor for each loop, L its length and t the number of rows on no loop. The spectrum with multiplicities and the list of loop lengths therefore determine each other. Call a row *recurrent* if it lies on a loop. F permutes the recurrent rows.

**At least 77.** Computing the loop lengths of all 88 representatives at widths 1 to 5 gives 77 different answers. The rules that remain together are the ten groups above.

**At most 77.** It remains to show that the rules in each group have the same loop lengths at every width.

## Two lemmas

**Swap lemma.** Let A: X → Y and B: Y → X be maps of finite sets. Then BA and AB have the same loop lengths.

*Proof.* A(BA) = (AB)A, so A sends loops of BA into loops of AB, and B does the reverse. On recurrent rows BA and AB are bijective, so A and B are injective there. Hence A is a bijection between the recurrent rows that carries one map to the other. ∎

**Weight lemma.** Let T be a shift by a fixed number of cells, possibly zero. If every one of F(x) is a one of T(x), for all x, then F(x) = T(x) for every recurrent x.

*Proof.* The number of ones never increases along a loop, so it is constant. Then F(x) and T(x) have equally many ones, and one contains the other. ∎

Conversely any set of rows that is closed under T and on which F = T consists of recurrent rows.

## Notation

(Sx)ᵢ = xᵢ₊₁. A row is *lone* if no two ones are adjacent, and *wide* if moreover any two consecutive ones have at least two zeros between them. A single one is compared with itself around the ring, so it is lone for n ≥ 2 and wide for n ≥ 3. The zero row is both. Let

* P(x)ᵢ = xᵢ ∨ xᵢ₋₁ and Q(x)ᵢ = xᵢ ∨ xᵢ₊₁,
* E(x)ᵢ = xᵢ ∧ ¬xᵢ₊₁, which marks the right end of each run of ones,
* D(x)ᵢ = xᵢ ⊕ xᵢ₊₁,
* N(x) = the complement of x.

## The ten groups

**0 and 8.** Rule 8 outputs one only on 011. Its outputs are lone, so a second step gives zero. Both rules have the zero row as their only loop.

**1 and 19.** Rule 1 is (NQ)P and Rule 19 is P(NQ). Apply the swap lemma.

**24 and 46.** Rule 24 is x ↦ E(x ⊕ S⁻¹x), and its outputs are lone. On lone rows x ⊕ S⁻¹x = P(x), so there Rule 24 is EP. Rule 46 is PE after reflection. Every recurrent row of Rule 24 is lone and E takes all rows to lone rows. Apply the swap lemma to P, from lone rows to all rows, and E, from all rows to lone rows.

**2 and 24.** Rule 2 outputs one only on 001, so its ones lie in Sx. By the weight lemma its recurrent rows satisfy F(x) = Sx, which excludes 011, 101 and 111. These are the wide rows, and Rule 2 acts on them as S. On lone rows Rule 24 is EP. P extends each one to its right neighbour, and E marks the ends of the resulting runs. If two ones are separated by a single zero, their runs merge and the number of ones drops. It never increases, so recurrent rows are wide. On wide rows Rule 24 is S⁻¹. The maps S and S⁻¹ have the same loop lengths on the same set of rows.

**4 and 12.** Rule 4 outputs one on 010, and Rule 12 on 010 and 011. Both only delete ones, so by the weight lemma the recurrent rows are the fixed rows. In both cases these are the lone rows.

**18 and 126.** Rule 126 outputs one unless its three inputs agree, so F₁₂₆ = P(D(x)). A check of cases gives D F₁₂₆ = F₁₈ D: both sides are one at i exactly when D(x)ᵢ = 0 and D(x)ᵢ₋₁ ≠ D(x)ᵢ₊₁.

* D is injective on the recurrent rows of Rule 126. If D(x) = D(y) then y is x or its complement. Rule 126 sends x and N(x) to the same row, and it is injective on recurrent rows, so y = x.
* D reaches every recurrent row of Rule 18. The image of D is the set of rows with an even number of ones. Rule 18 outputs one at a zero with exactly one neighbour equal to one. A run of at least two zeros between ones contributes two such cells, and a run of one zero contributes none. So outputs of Rule 18 have evenly many ones. Thus F₁₈ restricted to the image of D contains all its loops. A semiconjugacy onto a finite set maps recurrent rows onto recurrent rows.

Hence D matches the loops of the two rules.

**36 and 72.** Rule 72 outputs one on 011 and 110. It only deletes ones, so its recurrent rows are fixed. They are the rows in which every run of ones has length exactly two. Rule 36 outputs one on 010 and 101. A check of all 128 windows of seven cells shows F₃₆³ = F₃₆² on every ring, so its recurrent rows are also fixed. They are the wide rows. P is a bijection from wide rows to rows whose runs all have length two. So both rules have equally many loops, all of length one.

**128 and 136.** Rule 128 outputs one on 111, and Rule 136 on 011 and 111. Both only delete ones. A fixed row with a one must have all ones. Both rules have two loops, each of length one.

**130 and 152.** Rule 130 outputs one on 001 and 111, so its ones lie in Sx. Its recurrent rows satisfy F(x) = Sx, which excludes 011 and 101. They are the wide rows and the row of all ones, and the rule acts on them as S. Rule 152 outputs one on 011, 100 and 111. Take a row that is not constant. Each run of ones loses its last cell, and gains the cell after it exactly when the following gap has length at least two. The number of ones never increases, so in a recurrent row all gaps have length at least two, at every time. A run of length at least two leaves behind a gap of length one, so all runs have length one. The recurrent rows are again the wide rows and the row of all ones, and the rule acts on them as S⁻¹.

**132 and 140.** Rule 132 outputs one on 010 and 111, and Rule 140 on 010, 011 and 111. Both only delete ones, so recurrent rows are fixed. Rule 132 excludes 011 and 110, and Rule 140 excludes 110. Around a ring these say the same thing: the row is lone or all ones.

**162 and 168.** Rule 162 outputs one on 001, 101 and 111, and Rule 168 on 011, 101 and 111. Both have their ones in Sx, so recurrent rows satisfy F(x) = Sx. Rule 162 excludes 011, which leaves the lone rows and the row of all ones. Rule 168 excludes 001, which leaves the complements of those rows. Complement commutes with S, so the loop lengths agree. ∎

The same argument shows that the graphs in a group differ only in their transient rows, up to relabelling. By the [two-ring theorem](CLASSIFICATION.md), the full graphs do differ at width 3 or 4.

## Reproduce

```sh
python3 experiments/zoo/spectra.py
python3 experiments/zoo/spectra_proof.py
```
