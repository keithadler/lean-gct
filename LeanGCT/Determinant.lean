module
/- Adapted from futurepaul/bitcoinmath (Apache-2.0), commit bff9a597cc478e9d46c00308589cad66adbd699d.
   AlgebraicRigidityIPS/{Statements/,}DeterminantsAndIPS.lean
   Extracted determinant bound, changed namespace/imports, exposed product lemma. -/
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
noncomputable section
namespace LeanGCT
open Finset MvPolynomial Matrix
set_option maxHeartbeats 2000000
noncomputable def affineMatrixPoly {K V : Type*} [CommRing K] [Fintype V] (n : ℕ)
    (A₀ : Matrix (Fin n) (Fin n) K) (A : V → Matrix (Fin n) (Fin n) K) : MvPolynomial V K :=
  (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v).det

/-- Exact determinantal representation of size `n` over `K`. -/
def HasExactDet {K V : Type*} [CommRing K] [Fintype V] (n : ℕ) (f : MvPolynomial V K) : Prop :=
  0 < n ∧ ∃ (A₀ : Matrix (Fin n) (Fin n) K) (A : V → Matrix (Fin n) (Fin n) K),
    affineMatrixPoly n A₀ A = f

/-- Formal Hessian matrix `(H_f(a))_{i,j} = (∂_i ∂_j f)(a)` over any `CommRing K`. -/
noncomputable def hessianMatrix {K V : Type*} [CommRing K]
    (f : MvPolynomial V K) (a : V → K) : Matrix V V K :=
  Matrix.of fun i j => MvPolynomial.eval a (pderiv i (pderiv j f))
/-- Generic `n × n` determinant polynomial `detPoly K n ∈ K[Fin n × Fin n]`. -/
noncomputable def detPoly (K : Type*) [CommRing K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)).det

/-- **Characteristic-Free First-Derivative Affine Chain Rule:** -/
theorem pderiv_aeval_affine_fin {K V W : Type*} [CommRing K] [Fintype V] [Fintype W]
    (b : W → K) (L : W → V → K) (f : MvPolynomial W K) (i : V) :
    pderiv i (MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v) f) =
      ∑ w : W, C (L w i) *
        MvPolynomial.aeval (fun u => C (b u) + ∑ v : V, C (L u v) * X v) (pderiv w f) := by
  classical
  let φ : MvPolynomial W K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v)
  change pderiv i (φ f) = ∑ w : W, C (L w i) * φ (pderiv w f)
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [φ]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p u ihp =>
    have hXu : pderiv i (φ (X u)) = C (L u i) := by
      simp only [φ, aeval_X, map_add, pderiv_C, zero_add, map_sum, pderiv_mul, pderiv_C,
        zero_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, pderiv_mul, ihp, hXu]
    have hpX : ∀ w : W, pderiv w (p * X u) = pderiv w p * X u + if w = u then p else 0 := by
      intro w
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [Ne.symm hwu, hwu]
    have hsplit :
        (∑ w : W, C (L w i) * φ (pderiv w (p * X u))) =
        (∑ w : W, C (L w i) * φ (pderiv w p) * φ (X u)) +
        (∑ w : W, if w = u then C (L w i) * φ p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hpX w, map_add, map_mul]
      by_cases hwu : w = u
      · subst hwu; simp; ring
      · simp [hwu]; ring
    rw [hsplit, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    have h1 : (∑ w : W, C (L w i) * φ (pderiv w p) * φ (X u)) =
        (∑ w : W, C (L w i) * φ (pderiv w p)) * φ (X u) := (Finset.sum_mul ..).symm
    rw [h1]; ring

/-- **Characteristic-Free Affine Pullback Formula for Hessians:**
For every commutative ring `K` (including `ZMod 2`) and every affine map `x ↦ b + L x`,
`H_{F ∘ φ}(a) = Lᵀ * H_F(b + L a) * L` (giving the field rank inequality in
`hessian_rank_affinePullback_le` below). -/
theorem hessian_affinePullback {K V W : Type*} [CommRing K] [Fintype V] [Fintype W]
    (b : W → K) (L : W → V → K) (F : MvPolynomial W K) (a : V → K) :
    hessianMatrix (MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v) F) a =
      (Matrix.of L)ᵀ * hessianMatrix F (fun w => b w + ∑ v : V, L w v * a v) * Matrix.of L := by
  classical
  let φ : MvPolynomial W K →ₐ[K] MvPolynomial V K :=
    MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v)
  let a' : W → K := fun w => b w + ∑ v : V, L w v * a v
  have heval_φ : ∀ p : MvPolynomial W K, MvPolynomial.eval a (φ p) = MvPolynomial.eval a' p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p w ihp =>
      simp only [map_mul, ihp, φ, aeval_X, map_add, eval_C, map_sum, eval_X, a']
  ext i j
  simp only [hessianMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  change MvPolynomial.eval a (pderiv i (pderiv j (φ F))) =
    ∑ w : W, (∑ u : W, L u i * MvPolynomial.eval a' (pderiv u (pderiv w F))) * L w j
  have h1 : pderiv j (φ F) = ∑ w : W, C (L w j) * φ (pderiv w F) := pderiv_aeval_affine_fin b L F j
  rw [h1, map_sum, map_sum]
  have hterm : ∀ w : W,
      MvPolynomial.eval a (pderiv i (C (L w j) * φ (pderiv w F))) =
        (∑ u : W, L u i * MvPolynomial.eval a' (pderiv u (pderiv w F))) * L w j := fun w => by
    have h2 : pderiv i (φ (pderiv w F)) = ∑ u : W, C (L u i) * φ (pderiv u (pderiv w F)) :=
      pderiv_aeval_affine_fin b L (pderiv w F) i
    rw [pderiv_C_mul, h2, map_mul, eval_C, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, eval_C, heval_φ]
    ring
  exact Finset.sum_congr rfl fun w _ => hterm w

theorem hessian_rank_affinePullback_le {K V W : Type*} [Field K] [Fintype V] [Fintype W]
    (b : W → K) (L : W → V → K) (F : MvPolynomial W K) (a : V → K) :
    (hessianMatrix (MvPolynomial.aeval (fun w => C (b w) + ∑ v : V, C (L w v) * X v) F) a).rank ≤
      (hessianMatrix F (fun w => b w + ∑ v : V, L w v * a v)).rank := by
  rw [hessian_affinePullback]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Diagonal `n × n` matrix with `1` on the first `min r n` diagonal entries and `0` elsewhere (rank `r` when `r ≤ n`). -/
def diagRank (K : Type*) [Zero K] [One K] (n r : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j ∧ i.val < r then 1 else 0

theorem pderiv_prod_distinct_vars {K V ι : Type*} [CommRing K] [DecidableEq V] [DecidableEq ι]
    (s : Finset ι) (g : ι → V) (hinj : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) (v : V) :
    pderiv v (∏ t ∈ s, (X (g t) : MvPolynomial V K)) =
      ∑ t ∈ s, if g t = v then ∏ u ∈ s.erase t, (X (g u) : MvPolynomial V K) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_insert ha]
    have hinj' : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y := fun x hx y hy h =>
      hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h
    rw [ih hinj', Finset.mul_sum, Finset.erase_insert ha]
    have h1 : (if g a = v then (1 : MvPolynomial V K) else 0) * ∏ x ∈ s, X (g x) =
        if g a = v then ∏ x ∈ s, X (g x) else 0 := by
      by_cases h : g a = v <;> simp [h]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : a ≠ t := fun h => ha (h ▸ ht)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    split_ifs <;> ring

private theorem detPoly_hessian_entry {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (i j k l : Fin n) :
    hessianMatrix (detPoly K n) (fun q => M q.1 q.2) (i, j) (k, l) =
      if i = k ∨ j = l then 0
      else ∑ σ : Equiv.Perm (Fin n),
        if σ i = j ∧ σ k = l then
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ t ∈ (Finset.univ.erase i).erase k, M t (σ t)
        else 0 := by
  classical
  simp only [hessianMatrix, Matrix.of_apply, detPoly, Matrix.det_apply, map_sum,
    Units.smul_def, zsmul_eq_mul]
  have hstep : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.eval (fun q => M q.1 q.2)
        (pderiv (i, j) (pderiv (k, l) (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) K) *
          ∏ t : Fin n, X (σ t, t)))) =
      if i = k ∨ j = l then 0
      else if σ j = i ∧ σ l = k then
        ((Equiv.Perm.sign σ : ℤ) : K) * ∏ t ∈ (Finset.univ.erase j).erase l, M (σ t) t
      else 0 := by
    intro σ
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin n) K) =
        C ((Equiv.Perm.sign σ : ℤ) : K) := by simp
    rw [hC, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C]
    have hinj1 : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ b ∈ Finset.univ,
        (σ a, a) = (σ b, b) → a = b := fun _ _ _ _ h => congrArg Prod.snd h
    rw [pderiv_prod_distinct_vars Finset.univ (fun t => (σ t, t)) hinj1 (k, l)]
    have hsum1 : (∑ t : Fin n, if (σ t, t) = (k, l) then
          ∏ u ∈ Finset.univ.erase t, (X (σ u, u) : MvPolynomial (Fin n × Fin n) K) else 0) =
        if σ l = k then ∏ u ∈ Finset.univ.erase l, X (σ u, u) else 0 := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro t _ htl; simp [htl]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [hsum1]
    by_cases hσl : σ l = k
    · simp only [hσl, ite_true]
      have hinj2 : ∀ a ∈ Finset.univ.erase l, ∀ b ∈ Finset.univ.erase l,
          (σ a, a) = (σ b, b) → a = b := fun _ _ _ _ h => congrArg Prod.snd h
      rw [pderiv_prod_distinct_vars (Finset.univ.erase l) (fun t => (σ t, t)) hinj2 (i, j)]
      by_cases hij : i = k ∨ j = l
      · simp only [hij, ite_true]
        suffices hz : (∑ t ∈ Finset.univ.erase l, if (σ t, t) = (i, j) then
            ∏ u ∈ (Finset.univ.erase l).erase t, (X (σ u, u) : MvPolynomial (Fin n × Fin n) K) else 0) = 0 by
          rw [hz, map_zero, mul_zero]
        refine Finset.sum_eq_zero fun t ht => ?_
        have htl : t ≠ l := (Finset.mem_erase.mp ht).1
        split_ifs with hpair
        · exfalso
          have h1 : σ t = i := congrArg Prod.fst hpair
          have h2 : t = j := congrArg Prod.snd hpair
          rcases hij with rfl | rfl
          · exact htl (σ.injective (h1.trans hσl.symm))
          · exact htl h2
        · rfl
      · simp only [hij, ite_false]
        push Not at hij
        have hjl : j ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hij.2, Finset.mem_univ j⟩
        rw [Finset.sum_eq_single j]
        · by_cases hσj : σ j = i
          · simp only [hσj, and_self, ite_true, map_prod, eval_X, Finset.erase_right_comm]
          · simp [hσj]
        · intro t _ htj; simp [htj]
        · intro h; exact absurd hjl h
    · simp [hσl]
  -- Re-index `σ ↦ σ⁻¹` to match `M t (σ t)` instead of `M (σ t) t`!
  simp only [hstep]
  by_cases hij : i = k ∨ j = l
  · simp [hij]
  · simp only [hij, ite_false]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    have hinv_eq : (Equiv.inv (Equiv.Perm (Fin n))) σ = σ⁻¹ := rfl
    rw [hinv_eq]
    have hsgn : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
    have hinvL : ∀ x : Fin n, σ⁻¹ (σ x) = x := fun x => by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
    have hinvR : ∀ x : Fin n, σ (σ⁻¹ x) = x := fun x => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    have hcond : (σ j = i ∧ σ l = k) ↔ (σ⁻¹ i = j ∧ σ⁻¹ k = l) := by
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨by rw [← h1, hinvL], by rw [← h2, hinvL]⟩
      · exact ⟨by rw [← h1, hinvR], by rw [← h2, hinvR]⟩
    by_cases hc : σ j = i ∧ σ l = k
    · have hc' : σ⁻¹ i = j ∧ σ⁻¹ k = l := hcond.mp hc
      simp only [hc, hc', hsgn]
      apply congrArg (fun x => ((Equiv.Perm.sign σ : ℤ) : K) * x)
      refine Finset.prod_bij (fun t _ => σ t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact ⟨fun h => ht.1 (σ.injective (h.trans hc.2.symm)),
               fun h => ht.2 (σ.injective (h.trans hc.1.symm))⟩
      · intro a _ b _ h; exact σ.injective h
      · intro t ht
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
        refine ⟨σ⁻¹ t, ?_, hinvR t⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => ht.1 (by rw [← hc.2, ← h, hinvR]),
               fun h => ht.2 (by rw [← hc.1, ← h, hinvR])⟩
      · intro t _; rw [hinvL]
    · have hc' : ¬ (σ⁻¹ i = j ∧ σ⁻¹ k = l) := fun h => hc (hcond.mpr h)
      simp only [hc, hc', ite_false]

private theorem diagRank_hessian_entry_zero_of_out {K : Type*} [CommRing K] {n r : ℕ}
    (i j k l : Fin n)
    (hcond : ¬ (∀ t : Fin n, t ≠ i → t ≠ k → t.val < r)) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, j) (k, l) = 0 := by
  rw [detPoly_hessian_entry]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · push Not at hcond
      obtain ⟨t, hti, htk, htr⟩ := hcond
      have htmem : t ∈ (Finset.univ.erase i).erase k := by simp [hti, htk]
      have hzero : diagRank K n r t (σ t) = 0 := by
        simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
        intro h; omega
      rw [Finset.prod_eq_zero htmem hzero, mul_zero]
    · rfl

private theorem diagRank_hessian_entry_zero_of_off {K : Type*} [CommRing K] {n r : ℕ}
    (hr : r + 1 = n) (i j k l : Fin n)
    (hi : i.val < n - 1) (hj_ne_i : j ≠ i) (hj_lt : j.val < n - 1) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, j) (k, l) = 0 := by
  rw [detPoly_hessian_entry]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · by_cases hk : k.val = n - 1
      · have hjk : j ≠ k := fun h => by omega
        have hjmem : j ∈ (Finset.univ.erase i).erase k := by simp [hj_ne_i, hjk]
        have hσj_ne : σ j ≠ j := fun h => hj_ne_i (σ.injective (hσ.1.trans h.symm)).symm
        have hzero : diagRank K n r j (σ j) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨heq, _⟩; exact absurd heq.symm hσj_ne
        rw [Finset.prod_eq_zero hjmem hzero, mul_zero]
      · let last : Fin n := ⟨n - 1, by omega⟩
        have hli : last ≠ i := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
        have hlk : last ≠ k := fun h => hk (congrArg Fin.val h).symm
        have hlmem : last ∈ (Finset.univ.erase i).erase k := by simp [hli, hlk]
        have hzero : diagRank K n r last (σ last) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨_, hlt⟩; dsimp [last] at hlt; omega
        rw [Finset.prod_eq_zero hlmem hzero, mul_zero]
    · rfl

private theorem diagRank_hessian_diag_row_only_last {K : Type*} [CommRing K] {n r : ℕ}
    (hr : r + 1 = n) (i k l : Fin n) (hi : i.val < n - 1)
    (hne : ¬ (k.val = n - 1 ∧ l.val = n - 1)) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, i) (k, l) = 0 := by
  rw [detPoly_hessian_entry]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · by_cases hk : k.val = n - 1
      · have hl : l.val < n - 1 := by have := l.isLt; omega
        have hli : l ≠ i := fun h => hij (Or.inr h.symm)
        have hlk : l ≠ k := fun h => by omega
        have hlmem : l ∈ (Finset.univ.erase i).erase k := by simp [hli, hlk]
        have hσl_ne : σ l ≠ l := fun h => hlk (σ.injective (hσ.2.trans h.symm)).symm
        have hzero : diagRank K n r l (σ l) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨heq, _⟩; exact absurd heq.symm hσl_ne
        rw [Finset.prod_eq_zero hlmem hzero, mul_zero]
      · let last : Fin n := ⟨n - 1, by omega⟩
        have hli : last ≠ i := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
        have hlk : last ≠ k := fun h => hk (congrArg Fin.val h).symm
        have hlmem : last ∈ (Finset.univ.erase i).erase k := by simp [hli, hlk]
        have hzero : diagRank K n r last (σ last) = 0 := by
          simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
          rintro ⟨_, hlt⟩; dsimp [last] at hlt; omega
        rw [Finset.prod_eq_zero hlmem hzero, mul_zero]
    · rfl

private theorem diagRank_hessian_entry_zero_of_r2 {K : Type*} [CommRing K] {n r : ℕ}
    (h2 : r + 2 = n) (i j k l : Fin n) (hnot : i.val < r ∨ j.val < r) :
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2) (i, j) (k, l) = 0 := by
  let t0 : Fin n := ⟨r, by omega⟩
  let t1 : Fin n := ⟨r + 1, by omega⟩
  rcases hnot with hi | hj
  · apply diagRank_hessian_entry_zero_of_out i j k l
    intro hall
    have h0i : t0 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
    have h1i : t1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
    by_cases h0k : t0 = k
    · have h1k : t1 ≠ k := fun h => by
        have := congrArg Fin.val (h.trans h0k.symm); dsimp [t0, t1] at this; omega
      have := hall t1 h1i h1k; dsimp [t1] at this; omega
    · have := hall t0 h0i h0k; dsimp [t0] at this; omega
  · rw [detPoly_hessian_entry]
    split_ifs with hij
    · rfl
    · refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with hσ
      · by_cases hi' : r ≤ i.val
        · by_cases hk' : r ≤ k.val
          · have hji : j ≠ i := fun h => by omega
            have hjk : j ≠ k := fun h => by omega
            have hjmem : j ∈ (Finset.univ.erase i).erase k := by simp [hji, hjk]
            have hσj : σ j ≠ j := fun h => hji (σ.injective (hσ.1.trans h.symm)).symm
            have hz0 : diagRank K n r j (σ j) = 0 := by
              simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨heq, _⟩; exact absurd heq.symm hσj
            rw [Finset.prod_eq_zero hjmem hz0, mul_zero]
          · by_cases hir : i.val = r
            · have h1i : t1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
              have h1k : t1 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
              have hmem1 : t1 ∈ (Finset.univ.erase i).erase k := by simp [h1i, h1k]
              have hz0 : diagRank K n r t1 (σ t1) = 0 := by
                simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
                rintro ⟨_, hlt⟩; dsimp [t1] at hlt; omega
              rw [Finset.prod_eq_zero hmem1 hz0, mul_zero]
            · have h0i : t0 ≠ i := fun h => hir (congrArg Fin.val h).symm
              have h0k : t0 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
              have hmem0 : t0 ∈ (Finset.univ.erase i).erase k := by simp [h0i, h0k]
              have hz0 : diagRank K n r t0 (σ t0) = 0 := by
                simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
                rintro ⟨_, hlt⟩; dsimp [t0] at hlt; omega
              rw [Finset.prod_eq_zero hmem0 hz0, mul_zero]
        · have h0i : t0 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega
          have h1i : t1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega
          by_cases h0k : t0 = k
          · have h1k : t1 ≠ k := fun h => by
              have := congrArg Fin.val (h.trans h0k.symm); dsimp [t0, t1] at this; omega
            have hmem1 : t1 ∈ (Finset.univ.erase i).erase k := by simp [h1i, h1k]
            have hz0 : diagRank K n r t1 (σ t1) = 0 := by
              simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨_, hlt⟩; dsimp [t1] at hlt; omega
            rw [Finset.prod_eq_zero hmem1 hz0, mul_zero]
          · have hmem0 : t0 ∈ (Finset.univ.erase i).erase k := by simp [h0i, h0k]
            have hz0 : diagRank K n r t0 (σ t0) = 0 := by
              simp only [diagRank, Matrix.of_apply, ite_eq_right_iff]
              rintro ⟨_, hlt⟩; dsimp [t0] at hlt; omega
            rw [Finset.prod_eq_zero hmem0 hz0, mul_zero]
      · rfl

private theorem matrix_rank_eq_rowSpan_finrank {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (M : Matrix α β K) :
    M.rank = Module.finrank K (Submodule.span K (Set.range fun a : α => M a)) := by
  classical
  rw [← Matrix.rank_transpose, Matrix.rank]
  suffices h : LinearMap.range Mᵀ.mulVecLin = Submodule.span K (Set.range fun a : α => M a) by
    rw [h]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : Mᵀ.mulVecLin v = ∑ a : α, v a • M a := by
      ext b; simp [Matrix.vecMul, dotProduct, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, ?_⟩
    ext b
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- **Exact Singular-Diagonal Determinant Hessian Ceiling Over EVERY Field `K` (Including `ZMod 2`!):**
For ANY `r < n` and ANY field `K`, `(hessianMatrix (detPoly K n) (diagRank K n r)).rank ≤ 2 * n`. -/
theorem det_hessian_diag_rank_le_two_mul {K : Type*} [Field K] {n r : ℕ} (hr : r < n) :
    (hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2)).rank ≤ 2 * n := by
  classical
  let H : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
    hessianMatrix (detPoly K n) (fun q => diagRank K n r q.1 q.2)
  change H.rank ≤ 2 * n
  rw [matrix_rank_eq_rowSpan_finrank H]
  by_cases hle : r + 2 < n
  · -- Case `r ≤ n - 3`: EVERY entry of `H` is `0`!
    have hH0 : ∀ a, H a = 0 := fun ⟨i, j⟩ => by
      ext ⟨k, l⟩
      apply diagRank_hessian_entry_zero_of_out i j k l
      intro hall
      let t0 : Fin n := ⟨r, by omega⟩
      let t1 : Fin n := ⟨r + 1, by omega⟩
      let t2 : Fin n := ⟨r + 2, by omega⟩
      by_cases h0 : t0 ≠ i ∧ t0 ≠ k
      · have := hall t0 h0.1 h0.2; dsimp [t0] at this; omega
      · by_cases h1 : t1 ≠ i ∧ t1 ≠ k
        · have := hall t1 h1.1 h1.2; dsimp [t1] at this; omega
        · have h2i : t2 ≠ i := by
            intro heq
            have hi2 : i.val = r + 2 := (congrArg Fin.val heq).symm
            have h0k : t0 = k := by
              by_contra hne; exact h0 ⟨fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega, hne⟩
            have h1k : t1 = k := by
              by_contra hne; exact h1 ⟨fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega, hne⟩
            have := congrArg Fin.val (h0k.trans h1k.symm); dsimp [t0, t1] at this; omega
          have h2k : t2 ≠ k := by
            intro heq
            have hk2 : k.val = r + 2 := (congrArg Fin.val heq).symm
            have h0i : t0 = i := by
              by_contra hne; exact h0 ⟨hne, fun h => by have := congrArg Fin.val h; dsimp [t0] at this; omega⟩
            have h1i : t1 = i := by
              by_contra hne; exact h1 ⟨hne, fun h => by have := congrArg Fin.val h; dsimp [t1] at this; omega⟩
            have := congrArg Fin.val (h0i.trans h1i.symm); dsimp [t0, t1] at this; omega
          have := hall t2 h2i h2k; dsimp [t2] at this; omega
    have hbot : Submodule.span K (Set.range (fun a => H a)) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨a, rfl⟩; exact hH0 a
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  · by_cases h2 : r + 2 = n
    · -- Case `r = n - 2`: only the 4 rows `(i, j)` with `i ≥ r ∧ j ≥ r` can be nonzero!
      let S4 : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => r ≤ p.1.val ∧ r ≤ p.2.val
      have hcard4 : S4.card ≤ 4 := by
        let T : Finset (Fin n) := Finset.univ.filter fun x : Fin n => r ≤ x.val
        have hT : T.card ≤ 2 := by
          have hsub : T ⊆ ({⟨r, by omega⟩, ⟨r + 1, by omega⟩} : Finset (Fin n)) := by
            intro x hx
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have hS4 : S4 = T ×ˢ T := by ext ⟨i, j⟩; simp [S4, T]
        rw [hS4, Finset.card_product]
        nlinarith
      let gens4 : Finset ((Fin n × Fin n) → K) := S4.image fun a => H a
      have hsub : Submodule.span K (Set.range (fun a => H a)) ≤
          Submodule.span K (gens4 : Set ((Fin n × Fin n) → K)) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        by_cases hmem : (i, j) ∈ S4
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩))
        · have hz : H (i, j) = 0 := by
            ext ⟨k, l⟩
            simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hmem
            exact diagRank_hessian_entry_zero_of_r2 h2 i j k l hmem
          change H (i, j) ∈ _
          rw [hz]; exact Submodule.zero_mem _
      calc Module.finrank K (Submodule.span K (Set.range (fun a => H a)))
          ≤ Module.finrank K (Submodule.span K (gens4 : Set ((Fin n × Fin n) → K))) :=
            Submodule.finrank_mono hsub
        _ ≤ gens4.card := by simpa using finrank_span_le_card (gens4 : Set ((Fin n × Fin n) → K))
        _ ≤ S4.card := Finset.card_image_le
        _ ≤ 4 := hcard4
        _ ≤ 2 * n := by omega
    · -- Case `r = n - 1`: every row is `0`, a multiple of `Pi.single (last, last) 1`, or in `Sstar` (`≤ 2n - 1`)!
      have hr1 : r + 1 = n := by omega
      let last : Fin n := ⟨n - 1, by omega⟩
      let Sstar : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p => p.1 = last ∨ p.2 = last
      have hcard_star : Sstar.card ≤ 2 * n - 1 := by
        let A : Finset (Fin n × Fin n) := Finset.univ.image fun j : Fin n => (last, j)
        let B : Finset (Fin n × Fin n) :=
          (Finset.univ.filter fun i : Fin n => i ≠ last).image fun i => (i, last)
        have hsub : Sstar ⊆ A ∪ B := by
          intro ⟨i, j⟩ hp
          simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_union]
          by_cases hi : i = last
          · left; subst hi; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          · right
            have hj : j = last := hp.resolve_left hi
            subst hj
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
        have hA : A.card ≤ n := (Finset.card_image_le).trans (by simp)
        have hB : B.card ≤ n - 1 := by
          refine (Finset.card_image_le).trans ?_
          have hfilt : (Finset.univ.filter fun i : Fin n => i ≠ last) = Finset.univ.erase last := by
            ext x; simp [Finset.mem_erase]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))
      let u0 : (Fin n × Fin n) → K := Pi.single (last, last) 1
      let gens : Finset ((Fin n × Fin n) → K) := insert u0 (Sstar.image fun a => H a)
      have hsub : Submodule.span K (Set.range (fun a => H a)) ≤ Submodule.span K (gens : Set _) := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        by_cases hstar : (i, j) ∈ Sstar
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), hstar, rfl⟩)))
        · simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hstar
          have hi_lt : i.val < n - 1 := by
            have := i.isLt; have hne : i.val ≠ n - 1 := fun h => hstar.1 (Fin.ext h); omega
          have hj_lt : j.val < n - 1 := by
            have := j.isLt; have hne : j.val ≠ n - 1 := fun h => hstar.2 (Fin.ext h); omega
          by_cases hji : j = i
          · subst hji
            have hrow : H (j, j) = (H (j, j) (last, last)) • u0 := by
              ext ⟨k, l⟩
              simp only [Pi.smul_apply, smul_eq_mul, u0, Pi.single_apply]
              by_cases hkl : (k, l) = (last, last)
              · cases hkl; simp
              · simp only [hkl, ite_false, mul_zero]
                have hne : ¬ (k.val = n - 1 ∧ l.val = n - 1) := by
                  rintro ⟨hk, hl⟩; exact hkl (Prod.ext (Fin.ext hk) (Fin.ext hl))
                exact diagRank_hessian_diag_row_only_last hr1 j k l hj_lt hne
            change H (j, j) ∈ _
            rw [hrow]
            exact Submodule.smul_mem _ _ (Submodule.subset_span
              (Finset.mem_coe.mpr (Finset.mem_insert_self u0 _)))
          · have hz : H (i, j) = 0 := by
              ext ⟨k, l⟩
              exact diagRank_hessian_entry_zero_of_off hr1 i j k l hi_lt hji hj_lt
            change H (i, j) ∈ _
            rw [hz]; exact Submodule.zero_mem _
      calc Module.finrank K (Submodule.span K (Set.range (fun a => H a)))
          ≤ Module.finrank K (Submodule.span K (gens : Set ((Fin n × Fin n) → K))) :=
            Submodule.finrank_mono hsub
        _ ≤ gens.card := by simpa using finrank_span_le_card (gens : Set ((Fin n × Fin n) → K))
        _ ≤ 1 + (Sstar.image fun a => H a).card := (Finset.card_insert_le _ _).trans (by omega)
        _ ≤ 1 + Sstar.card := Nat.add_le_add_left Finset.card_image_le 1
        _ ≤ 1 + (2 * n - 1) := Nat.add_le_add_left hcard_star 1
        _ = 2 * n := by omega

private theorem matrix_isUnit_of_injective_mulVecLin {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hinj : Function.Injective M.mulVecLin) : IsUnit M := by
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
  let N : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hN_mulVec : ∀ v : Fin n → K, N *ᵥ v = e.symm v := fun v => by
    simp [N]
  have hMN : M * N = 1 := by
    ext i j
    have h1 : (M * N) i j = ((M * N) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← Matrix.mulVec_mulVec, hN_mulVec]
    change (e (e.symm (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e.apply_symm_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  have hNM : N * M = 1 := by
    ext i j
    have h1 : (N * M) i j = ((N * M) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← Matrix.mulVec_mulVec, hN_mulVec]
    change (e.symm (e (Pi.single j 1))) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e.symm_apply_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  exact isUnit_iff_exists.mpr ⟨N, hMN, hNM⟩

/-- Existence of rank normal form `P * M * Q = diagRank K n r` (`r < n`) for every singular matrix
`M` (`M.det = 0`) over EVERY field `K` (including `ZMod 2`!). -/
private theorem exists_diagRank_of_det_eq_zero {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hdet : M.det = 0) :
    ∃ (r : ℕ) (_ : r < n) (P Q : Matrix (Fin n) (Fin n) K),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P * M * Q = diagRank K n r := by
  classical
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin M
  let r : ℕ := Module.finrank K (LinearMap.range f)
  have hr_lt : r < n := by
    by_contra hge
    push Not at hge
    have htop : LinearMap.range f = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (Fin n → K) :=
        Submodule.finrank_le _
      rw [Module.finrank_fin_fun] at hle ⊢
      exact le_antisymm hle hge
    have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
    have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hsurj
    have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
      (matrix_isUnit_of_injective_mulVecLin M hinj)
    exact hunit.ne_zero hdet
  obtain ⟨U, hU_raw⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hU : IsCompl U (LinearMap.ker f) := hU_raw.symm
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let eU : U ≃ₗ[K] LinearMap.range f :=
    LinearEquiv.ofBijective
      ((f.domRestrict U).codRestrict (LinearMap.range f) (fun u => ⟨u.1, rfl⟩))
      ⟨fun u₁ u₂ h => by
        have hsub : f (u₁.1 - u₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val h
        have hmem : u₁.1 - u₂.1 ∈ U ⊓ LinearMap.ker f :=
          ⟨U.sub_mem u₁.2 u₂.2, LinearMap.mem_ker.mpr hsub⟩
        rw [hU.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
        exact Subtype.ext hmem,
       fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := hy
        have htop : LinearMap.ker f ⊔ U = ⊤ := hU_raw.sup_eq_top
        have hx : x ∈ LinearMap.ker f ⊔ U := htop ▸ Submodule.mem_top
        obtain ⟨k, hk, u, hu, hku⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        change f u = f x
        rw [← hku, map_add, LinearMap.mem_ker.mp hk, zero_add]⟩
  have hdimU : Module.finrank K U = r := eU.finrank_eq
  have hdimKer : Module.finrank K (LinearMap.ker f) = n - r := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker f)
    rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hdimU] at hadd
    omega
  have hdimW : Module.finrank K W = n - r := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun] at hadd
    omega
  let bU : Module.Basis (Fin r) K U := (Module.finBasis K U).reindex (finCongr hdimU)
  let bKer : Module.Basis (Fin (n - r)) K (LinearMap.ker f) :=
    (Module.finBasis K (LinearMap.ker f)).reindex (finCongr hdimKer)
  let bW : Module.Basis (Fin (n - r)) K W := (Module.finBasis K W).reindex (finCongr hdimW)
  let bIm : Module.Basis (Fin r) K (LinearMap.range f) := bU.map eU
  have hrn : r + (n - r) = n := Nat.add_sub_of_le (le_of_lt hr_lt)
  let eIdx : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr hrn)
  let bDom : Module.Basis (Fin n) K (Fin n → K) :=
    ((bU.prod bKer).map (Submodule.prodEquivOfIsCompl U (LinearMap.ker f) hU)).reindex eIdx
  let bCod : Module.Basis (Fin n) K (Fin n → K) :=
    ((bIm.prod bW).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) W hW)).reindex eIdx
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun row col => bDom col row
  let R : Matrix (Fin n) (Fin n) K := Matrix.of fun row col => bCod col row
  have hQ_unit : IsUnit Q := by
    apply matrix_isUnit_of_injective_mulVecLin
    intro v₁ v₂ hv
    have hlin : ∀ v : Fin n → K, Q *ᵥ v = ∑ j : Fin n, v j • bDom j := fun v => by
      ext i; simp [Q, Matrix.mulVec, dotProduct, mul_comm]
    have heq : ∑ j : Fin n, v₁ j • bDom j = ∑ j : Fin n, v₂ j • bDom j := by
      rw [← hlin v₁, ← hlin v₂]; exact hv
    have hli := bDom.linearIndependent
    exact Fintype.linearIndependent_iff.mp hli (v₁ - v₂)
      (by simp [sub_smul, Finset.sum_sub_distrib, heq]) |> fun h => funext fun j => sub_eq_zero.mp (h j)
  have hR_unit : IsUnit R := by
    apply matrix_isUnit_of_injective_mulVecLin
    intro v₁ v₂ hv
    have hlin : ∀ v : Fin n → K, R *ᵥ v = ∑ j : Fin n, v j • bCod j := fun v => by
      ext i; simp [R, Matrix.mulVec, dotProduct, mul_comm]
    have heq : ∑ j : Fin n, v₁ j • bCod j = ∑ j : Fin n, v₂ j • bCod j := by
      rw [← hlin v₁, ← hlin v₂]; exact hv
    have hli := bCod.linearIndependent
    exact Fintype.linearIndependent_iff.mp hli (v₁ - v₂)
      (by simp [sub_smul, Finset.sum_sub_distrib, heq]) |> fun h => funext fun j => sub_eq_zero.mp (h j)
  let P : Matrix (Fin n) (Fin n) K := R⁻¹
  have hP_unit : IsUnit P := by
    have : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
    exact (Matrix.isUnit_iff_isUnit_det P).mpr (by rw [Matrix.det_nonsing_inv]; exact this.ringInverse)
  have hPR : P * R = 1 := Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  refine ⟨r, hr_lt, P, Q, ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero,
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit).ne_zero, ?_⟩
  have hMQ : M * Q = R * diagRank K n r := by
    ext row col
    have hL : (M * Q) row col = f (bDom col) row := by
      simp [f, Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hR_col : (R * diagRank K n r) row col =
        if col.val < r then bCod col row else 0 := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single col]
      · simp [R, diagRank]
      · intro j _ hj; simp [diagRank, hj]
      · intro h; exact absurd (Finset.mem_univ col) h
    rw [hL, hR_col]
    obtain ⟨s, rfl⟩ := eIdx.surjective col
    rcases s with k | k
    · have hlt : (eIdx (Sum.inl k)).val < r := by
        simp [eIdx, finSumFinEquiv, finCongr]
      have hdom : bDom (eIdx (Sum.inl k)) = (bU k).1 := by
        simp only [bDom, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply]
        simp
      have hcod : bCod (eIdx (Sum.inl k)) = f (bU k).1 := by
        simp only [bCod, bIm, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply]
        simp [eU]; rfl
      simp only [hlt, ite_true, hdom, hcod]
    · have hge : ¬ (eIdx (Sum.inr k)).val < r := by
        simp [eIdx, finSumFinEquiv, finCongr]
      have hdom : bDom (eIdx (Sum.inr k)) = (bKer k).1 := by
        simp only [bDom, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply]
        simp
      simp only [hge, ite_false, hdom]
      have hk0 : f (bKer k).1 = 0 := LinearMap.mem_ker.mp (bKer k).2
      rw [hk0]; rfl
  calc P * M * Q = P * (M * Q) := Matrix.mul_assoc P M Q
    _ = P * (R * diagRank K n r) := by rw [hMQ]
    _ = (P * R) * diagRank K n r := (Matrix.mul_assoc P R _).symm
    _ = diagRank K n r := by rw [hPR, Matrix.one_mul]

/-- **Universal Characteristic-Free Mignon–Ressayre Determinantal Lower Bound (SURVIVES IN CHAR 2!):**
Over **EVERY field `K` (including `𝔽₂ = ZMod 2`!)**, for EVERY polynomial `f ∈ K[V]`, EVERY zero
`a : V → K` (`eval a f = 0`), and EVERY exact `n × n` determinantal representation `HasExactDet n f`:
`(hessianMatrix f a).rank ≤ 2 * n`! -/
theorem mignon_ressayre_hessian_lb_any_field {K V : Type*} [Field K] [Fintype V]
    {n : ℕ} {f : MvPolynomial V K} (hdet : HasExactDet n f) (a : V → K)
    (hzero : MvPolynomial.eval a f = 0) :
    (hessianMatrix f a).rank ≤ 2 * n := by
  classical
  obtain ⟨_, A₀, A, hAf⟩ := hdet
  -- Shift `M₀ = A₀ + ∑ v, a v • A v`, which has `M₀.det = eval a f = 0`!
  let M₀ : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => A₀ i j + ∑ v : V, A v i j * a v
  have hM0_det : M₀.det = 0 := by
    rw [← hzero, ← hAf, affineMatrixPoly, RingHom.map_det]
    congr 1; ext i j
    simp [M₀, Matrix.of_apply, map_add, map_sum, map_mul, eval_C, eval_X]
  obtain ⟨r, hr_lt, P, Q, hPdet, hQdet, hPMQ⟩ := exists_diagRank_of_det_eq_zero M₀ hM0_det
  -- Transform `A` by `(P, Q)`: `(P * A_mat * Q).det = (P.det * Q.det) • f`!
  let c : K := P.det * Q.det
  have hc : c ≠ 0 := mul_ne_zero hPdet hQdet
  let B₀ : Matrix (Fin n) (Fin n) K := P * A₀ * Q
  let B : V → Matrix (Fin n) (Fin n) K := fun v => P * A v * Q
  have hB_pull :
      MvPolynomial.aeval (fun q : Fin n × Fin n =>
        C (B₀ q.1 q.2) + ∑ v : V, C (B v q.1 q.2) * X v) (detPoly K n) = C c * f := by
    rw [detPoly, AlgHom.map_det, ← hAf, affineMatrixPoly]
    have hmap : ∀ M : Matrix (Fin n) (Fin n) K,
        (M.map (C : K →+* MvPolynomial V K)).det = C M.det := fun M => (RingHom.map_det C M).symm
    have hc_eq : C c * (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v).det =
        (P.map C * (Matrix.of fun i j => C (A₀ i j) + ∑ v : V, C (A v i j) * X v) * Q.map C).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hmap P, hmap Q]
      dsimp [c]; rw [map_mul]; ring
    rw [hc_eq]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X,
      Matrix.mul_apply, B₀, B]
    have h1 : ∑ x : Fin n, (∑ y : Fin n, C (P i y) * (C (A₀ y x) + ∑ v : V, C (A v y x) * X v)) *
        C (Q x j) =
        C (∑ x : Fin n, (∑ y : Fin n, P i y * A₀ y x) * Q x j) +
        ∑ v : V, C (∑ x : Fin n, (∑ y : Fin n, P i y * A v y x) * Q x j) * X v := by
      simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul,
        map_sum, map_mul]
      congr 1
      calc ∑ x : Fin n, ∑ y : Fin n, ∑ v : V, C (P i y) * (C (A v y x) * X v) * C (Q x j)
          = ∑ x : Fin n, ∑ v : V, ∑ y : Fin n, C (P i y) * (C (A v y x) * X v) * C (Q x j) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ v : V, ∑ x : Fin n, ∑ y : Fin n, C (P i y) * (C (A v y x) * X v) * C (Q x j) :=
            Finset.sum_comm
        _ = ∑ v : V, ∑ x : Fin n, ∑ y : Fin n, C (P i y) * C (A v y x) * C (Q x j) * X v := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => by ring
    exact h1.symm
  -- The Hessian of `C c * f` is `c • H_f(a)`, which has the EXACT SAME rank since `c ≠ 0`!
  have hH_smul : hessianMatrix (C c * f) a = c • hessianMatrix f a := by
    ext i j
    simp [hessianMatrix, Matrix.of_apply]
  have hrk_smul : (hessianMatrix f a).rank = (hessianMatrix (C c * f) a).rank := by
    rw [hH_smul]
    have hsmul : c • hessianMatrix f a = (c • (1 : Matrix V V K)) * hessianMatrix f a := by simp
    rw [hsmul]
    apply le_antisymm
    · have hrec : hessianMatrix f a =
          (c⁻¹ • (1 : Matrix V V K)) * ((c • (1 : Matrix V V K)) * hessianMatrix f a) := by
        simp [smul_smul, mul_inv_cancel₀ hc]
      conv_lhs => rw [hrec]
      exact Matrix.rank_mul_le_right _ _
    · exact Matrix.rank_mul_le_right _ _
  -- Check that the affine pullback sends `a` to `diagRank K n r`!
  have ha_img : (fun q : Fin n × Fin n => B₀ q.1 q.2 + ∑ v : V, B v q.1 q.2 * a v) =
      (fun q => diagRank K n r q.1 q.2) := by
    funext ⟨i, j⟩
    have hij := congrFun (congrFun hPMQ i) j
    rw [← hij]
    simp only [B₀, B, M₀, Matrix.mul_apply, Matrix.of_apply]
    simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hrk_smul, ← hB_pull]
  have hpb := hessian_rank_affinePullback_le (fun q : Fin n × Fin n => B₀ q.1 q.2)
    (fun q v => B v q.1 q.2) (detPoly K n) a
  rw [ha_img] at hpb
  exact hpb.trans (det_hessian_diag_rank_le_two_mul hr_lt)
end LeanGCT
