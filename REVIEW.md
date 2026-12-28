# A GCT review of this repo

Ketan Mulmuley and Milind Sohoni started geometric complexity theory (GCT) in 2001. **They did not write this review and have not seen this repo.** Claude wrote it in December 2026 by asking what their published program would want from a formal project like this one. Each item below is now done, and each says what Lean proves and what it does not.

## What the program would ask for

GCT turns Valiant's permanent-versus-determinant question into geometry: is the padded permanent in the closure of the determinant's orbit? Two things matter most. The geometry has to really capture the complexity question, and the proofs should come from symmetry. Before this review the repo proved the Mignon–Ressayre lower bound and stated the orbit-closure conjecture, but nothing linked the two.

| # | Request | What was done | Where |
|---|---|---|---|
| 1 | Show that degenerations stay in the closure | Every linear substitution, singular or not, lands in the orbit closure, over any infinite field (`subst_mem_closure`) | [Bridge.lean](LeanGCT/Bridge.lean) |
| 2 | Connect exact representations to orbit closures | Homogenizing a size-d representation writes the padded permanent as a substitution into the d × d determinant (`padded_eq_subst`, `exact_mem_closure`) | [Bridge.lean](LeanGCT/Bridge.lean) |
| 3 | Show that the stated conjecture is worth proving | The repo's `GCT` conjecture implies dc(permₙ) eventually exceeds every polynomial (`gct_dc`) | [Bridge.lean](LeanGCT/Bridge.lean) |
| 4 | Prove the determinant's symmetries | det(AXB) = det A · det B · det X and det Xᵀ = det X as polynomial identities (`det_sandwich`, `det_flip`) | [Symmetry.lean](LeanGCT/Symmetry.lean) |
| 5 | Prove the permanent's symmetries | Permuting and scaling rows and columns, and transposing (`perm_monomial`, `perm_flip`) | [Symmetry.lean](LeanGCT/Symmetry.lean) |
| 6 | Show the asymmetry | Adding one row to another fixes the determinant and changes the permanent, for every n ≥ 2 (`shear_separates`) | [Symmetry.lean](LeanGCT/Symmetry.lean) |
| 7 | Compare forms of the same degree | The determinant, permanent and padded permanent are homogeneous of the right degrees | [Symmetry.lean](LeanGCT/Symmetry.lean) |
| 8 | Calibrate the measure | dc(f) is at least the degree of f, and dc(detₙ) = n exactly (`totalDegree_le_dc`, `dc_det`) | [Symmetry.lean](LeanGCT/Symmetry.lean) |
| 9 | Make the lower-bound argument visible | An interactive page computes both Hessians exactly and shows the n² versus 2d comparison, plus the row-shear asymmetry | [hessian.html](https://keithadler.github.io/lean-gct/hessian.html) |
| 10 | State honestly where the program stands | The section below, with sources | This file |

## What remains out of reach

- **The direction that matters is still open.** Lean proves that orbit-closure separation would give superpolynomial dc. It proves no separation. Nothing here makes progress on VP versus VNP.
- **Border complexity is not formalized.** The orbit closure contains limits of small determinants, which measure border determinantal complexity. Landsberg, Manivel and Ressayre (2013) proved the n²/2 bound for it. Lean here covers only exact representations.
- **Symmetries are proved, characterization is not.** That the determinant and permanent are determined by their stabilizers (Frobenius for the determinant, Marcus and May for the permanent) is not in Lean here.
- **No representation theory.** GCT's obstructions are representation-theoretic multiplicities. None of that machinery is formalized here.

## Related formal work

Other Lean projects cover nearby ground. This list comes from a search in December 2026 and may be incomplete.

| Project | What it formalizes | How it relates |
|---|---|---|
| [OpenAI, cubic bound](https://github.com/openai/math/tree/main/lean/OAI/Algebra/Determinantal) | Exact and border determinantal complexity of the complex m × m permanent is at least m³/(5529600e) for m ≥ 1408 (`permanent_cubic_lower_bounds`) | A far stronger bound than n²/2 as m grows. It passes n²/2 only when m exceeds about 7.5 million. It does not define the determinant's orbit closure or the padded permanent. At commit 0364b3e the proof is 57 files, about 21,000 lines, with no `sorry`. We did not build it. |
| [prasincs/formal-math, orbit-closure](https://github.com/prasincs/formal-math/tree/main/orbit-closure) | Claims the padded permanent is not in the orbit closure of the determinant of size mᶜ + 1 over ℂ, and that border complexity is superpolynomial | This is the separation that `GCT` states. It is derived from [Anthropic's VP ≠ VNP formalization](https://github.com/anthropics/formal-math/tree/main/vp-vnp), which was written by AI models and which its README says no human mathematician has checked. Its README says the step from representations to orbit-closure membership, proved here, is not formalized there. |
| [cslib-community](https://github.com/cslib-community/complexitylib/issues/3384) and [arXiv 2612.23453](https://arxiv.org/abs/2612.23453) | The Mignon–Ressayre bound, and machine-checked bounds for regular representations at n = 5, 6, 7 | Overlaps with [Rank.lean](LeanGCT/Rank.lean). |

So the n²/2 bound and stronger bounds exist elsewhere in Lean. We found no other formalization of `subst_mem_closure`, `exact_mem_closure` or `gct_dc`. We did not check one further project that is said to cover the consequence for orbit closures, so we make no priority claim.

## Where GCT stands

- Mulmuley and Sohoni, *Geometric Complexity Theory I* (SIAM J. Comput., 2001) and *II* (2008), set out the program.
- Mignon and Ressayre (2004) proved dc(permₙ) ≥ n²/2 for every n, and Lean checks it here. Landsberg, Manivel and Ressayre extended it to border complexity in 2013.
- Two later results beat n²/2, and neither is in Lean here. Over the real numbers, [Yabe (2015)](https://arxiv.org/abs/1504.00151) proves dc(permₙ) ≥ (n − 1)² + 1. A December 2026 preprint by [Ju](https://arxiv.org/abs/2612.16495) proves ⌈2(n − 2)(n − 3)/3⌉ + 1 for border complexity when n ≥ 4. It works over the complex numbers. That bound passes n²/2 from n = 19, and because border complexity never exceeds dc, it bounds dc too. It is a preprint and has not yet been through peer review.
- The README's provenance section links a separate Lean development that reports a stronger cubic bound for large complex permanents. This review did not check that work.
- The best general upper bound is dc(permₙ) ≤ 2ⁿ − 1 (Grenet, 2011). For n = 3 the exact value is 7 (Alper, Bogart and Velasco, 2017). Lean here proves dc(perm₃) ≤ 7 and dc(perm₂) = 2.
- The simplest kind of obstruction, an occurrence obstruction, cannot separate the padded permanent from the determinant (Bürgisser, Ikenmeyer and Panova, 2019). Multiplicity obstructions remain possible.
