# Rules 24 and 46 on a finite ring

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

I did not locate an earlier statement of this exact parity criterion in
the material reviewed. A general theorem stated using different terminology
or equivalent rule numbers could include this case. No priority is claimed.
