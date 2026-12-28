# lean-gct

Lean 4 proofs of the Mignon–Ressayre lower bound and two small permanent identities.

For every field K of characteristic zero, the permanent of an n × n matrix of independent variables satisfies **dc(permₙ) ≥ ⌈n²/2⌉**. The main theorem has no rank hypotheses.

```lean
theorem dc_bound (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (↑((n * n + 1) / 2) : ℕ∞) ≤ dc (permPoly K n)
```

## What Lean checks

| Result | Declaration |
| --- | --- |
| An affine matrix pencil is equivalent to an affine substitution into the generic determinant | [projection_iff](LeanGCT/Complexity.lean) |
| The infimum equals the least positive witness whenever one exists | [dc_eq_find](LeanGCT/Complexity.lean) |
| Flipping the upper-right sign turns a 2 × 2 determinant into the permanent over any commutative ring | [sign_flip](LeanGCT/Small.lean) |
| dc(perm₂) = 2 in characteristic zero | [dc_perm_two](LeanGCT/Small.lean) |
| dc(perm₃) ≤ 7 over every field, by an explicit matrix and two Schur complements | [dc_perm_three_le](LeanGCT/Small.lean) |
| Every size d representation of permₙ for n ≥ 2 satisfies n² ≤ 2d in characteristic zero | [mignon_ressayre](LeanGCT/Rank.lean) |
| The rounded bound for all n, including the trivial cases | [dc_bound](LeanGCT/Complexity.lean) |

All polynomial identities use Mathlib's `MvPolynomial`, `Matrix.permanent` and `Matrix.det`. Sizes start at one. The extended natural value ∞ handles an empty family of representations. The lower bound does not require a general existence theorem.

## Proof guide

1. [Counting](LeanGCT/Counting.lean) counts permutations with up to three prescribed images by swapping unused values.
2. [Entries](LeanGCT/Entries.lean) evaluates formal second partial derivatives at the all-ones matrix with one diagonal entry changed to 1 − n. The permanent vanishes there. A Hessian entry vanishes for a repeated row or column. The other entries take two possible values.
3. [Rank](LeanGCT/Rank.lean) groups the coordinates by column and proves the Hessian has trivial kernel. Its rank is n².
4. [Determinant](LeanGCT/Determinant.lean) gives the affine chain rule and the rank bound 2d at a zero of an affine determinant of size d. Comparing ranks proves the claim.

## Orbit closures

[Orbit](LeanGCT/Orbit.lean) defines a GL action by linear substitutions and describes Zariski closure using polynomial equations in the coefficients. It proves invariance under a change of orbit representative. For m < d the permanent occupies the leading m × m block and is multiplied by a fresh variable to the power d − m. `Separation` and `GCT` **state conjectures**. No orbit-closure separation is claimed.

## Reproduce the check

With Git and [Elan](https://github.com/leanprover/elan) installed and access to this repository, run

```sh
git clone https://github.com/keithadler/lean-gct.git
cd lean-gct
lake exe cache get
./check.sh
```

The script scans the Lean sources for placeholders and extra axioms, runs `lake build`, then runs `lake env lean Audit.lean`. The audit rejects theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the axiom sets of the main declarations.

## Check record

- Lean 4.36.0 on Apple silicon, Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Local rebuild with project build artifacts removed and the pinned dependency cache retained.
- Passed `./check.sh` on 2026-12-27. Lake completed 3,850 jobs. The audit checked 51 theorem declarations in the LeanGCT namespace. No `sorry` or unexpected axioms were found.

## Provenance and prior work

The mathematical argument is due to Thierry Mignon and Nicolas Ressayre, *A quadratic bound for the determinant and permanent problem* (2004).

[futurepaul/bitcoinmath](https://github.com/futurepaul/bitcoinmath/tree/bff9a597cc478e9d46c00308589cad66adbd699d/packages/algebraic-rigidity-and-ips/AlgebraicRigidityIPS) supplies the Apache-2.0 determinant-side proof. This project extracts definitions and proofs from `Statements/DeterminantsAndIPS.lean` and `DeterminantsAndIPS.lean`, adjusts imports and namespaces, and adapts the differentiation argument to the unsigned permanent. See the file headers and [license](LICENSE).

The [OpenGoat permanent Hessian task](https://opengoat.com/c/pnp/t/109fc946de7006f148c739d7dada91da0847ac3bd941929b76d3cd8267ae76a1) records a prior accepted certificate. Its [parent task](https://opengoat.com/c/pnp/t/ba43d013541e5d44ce4fc2ad889a146f2a9486d1a889d8031c5f91bc02c9ef28) concerns the full bound. This repository makes no priority claim. [OpenAI's Lean development](https://github.com/openai/math/blob/main/lean/docs/108.md) documents a separate, asymptotically stronger cubic bound for large complex permanents, including border representations.

Licensed under [Apache 2.0](LICENSE).
