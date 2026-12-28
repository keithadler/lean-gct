module
public import LeanGCT.Bridge
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Symmetries and degrees of the determinant and the permanent.

GCT rests on the fact that both polynomials are determined by their symmetries, and
that the determinant has far more of them. This file proves the symmetries, shows
one that the permanent lacks, and computes the degrees that fix both sides of the
orbit-closure question. -/

@[expose] public section
noncomputable section
namespace LeanGCT
open Matrix MvPolynomial Finset Equiv

variable {K : Type*} [Field K] {n : ℕ}

lemma mapMatrix_X (M : Matrix (Cells n) (Cells n) K) :
    (substVars M).mapMatrix (of fun i j => (X (i, j) : MvPolynomial (Cells n) K)) =
      of fun k l => ∑ c, C (M c (k, l)) * X c := by
  ext k l
  simp [substVars]

lemma map_permanent_alg {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    f M.permanent = (M.map f).permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

lemma map_permanent {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) : f M.permanent = (M.map f).permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

/-- `X ↦ A X B`. -/
def sandwich (A B : Matrix (Fin n) (Fin n) K) : Matrix (Cells n) (Cells n) K :=
  fun c kl => A kl.1 c.1 * B c.2 kl.2

/-- `X ↦ Xᵀ`. -/
def flip : Matrix (Cells n) (Cells n) K := fun c kl => if c = (kl.2, kl.1) then 1 else 0

/-- `X ↦ D₁ P X Q D₂`, permuting rows and columns and scaling them. -/
def monomial (σ τ : Perm (Fin n)) (a b : Fin n → K) : Matrix (Cells n) (Cells n) K :=
  fun c kl => if c = (σ kl.1, τ kl.2) then a kl.1 * b kl.2 else 0

/-- `det (A X B) = det A · det B · det X`. -/
theorem det_sandwich (A B : Matrix (Fin n) (Fin n) K) :
    substVars (sandwich A B) (detPoly K n) = C (A.det * B.det) * detPoly K n := by
  have e : (substVars (sandwich A B)).mapMatrix (of fun i j => (X (i, j) : MvPolynomial (Cells n) K)) =
      A.map C * (of fun i j => X (i, j)) * B.map C := by
    rw [mapMatrix_X]
    refine Matrix.ext fun k l => ?_
    simp only [of_apply, sandwich, Matrix.mul_apply, Matrix.map_apply, Fintype.sum_prod_type,
      Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  rw [detPoly, AlgHom.map_det, e, det_mul, det_mul, map_mul,
    show (A.map C).det = C A.det from (RingHom.map_det C A).symm,
    show (B.map C).det = C B.det from (RingHom.map_det C B).symm]
  ring

theorem det_flip : substVars (flip (n := n) (K := K)) (detPoly K n) = detPoly K n := by
  have e : (substVars (flip (n := n) (K := K))).mapMatrix
      (of fun i j => (X (i, j) : MvPolynomial (Cells n) K)) = (of fun i j => X (i, j))ᵀ := by
    rw [mapMatrix_X]
    ext k l
    simp [flip, apply_ite C, ite_mul]
  rw [detPoly, AlgHom.map_det, e, det_transpose]

lemma permanent_scale {R : Type*} [CommRing R] (a b : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (of fun i j => a i * M i j * b j).permanent = (∏ i, a i) * (∏ i, b i) * M.permanent := by
  simp only [Matrix.permanent, of_apply, Finset.mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp π a]
  ring

/-- Permuting rows and columns and scaling them multiplies the permanent by the scale. -/
theorem perm_monomial (σ τ : Perm (Fin n)) (a b : Fin n → K) :
    substVars (monomial σ τ a b) (permPoly K n) = C ((∏ i, a i) * ∏ i, b i) * permPoly K n := by
  rw [permPoly, map_permanent_alg]
  have e : (of fun i j => (X (i, j) : MvPolynomial (Cells n) K)).map (substVars (monomial σ τ a b)) =
      of fun k l => C (a k) * ((of fun i j => (X (i, j) : MvPolynomial (Cells n) K)).submatrix σ τ) k l * C (b l) := by
    refine Matrix.ext fun k l => ?_
    simp [substVars, monomial, apply_ite C, ite_mul, map_mul]
    ring
  rw [e, permanent_scale, show (of fun i j => (X (i, j) : MvPolynomial (Cells n) K)).submatrix σ τ =
      ((of fun i j => X (i, j)).submatrix σ id).submatrix id τ from rfl,
    permanent_permute_rows, permanent_permute_cols, map_mul, map_prod, map_prod]

theorem perm_flip : substVars (flip (n := n) (K := K)) (permPoly K n) = permPoly K n := by
  rw [permPoly, map_permanent_alg]
  have e : (of fun i j => (X (i, j) : MvPolynomial (Cells n) K)).map (substVars flip) =
      (of fun i j => X (i, j))ᵀ := by
    refine Matrix.ext fun k l => ?_
    simp [substVars, flip, apply_ite C, ite_mul]
  rw [e, permanent_transpose]

/-- **The determinant has a symmetry the permanent lacks.** Adding row 1 to row 0
fixes the determinant but changes the permanent. -/
theorem shear_separates [CharZero K] (hn : 2 ≤ n) :
    substVars (sandwich (transvection ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : K)) 1) (detPoly K n) =
      detPoly K n ∧
    substVars (sandwich (transvection ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : K)) 1) (permPoly K n) ≠
      permPoly K n := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨by simp [det_sandwich, det_transvection_of_ne _ _ hne], ?_⟩
  intro heq
  have := congrArg (eval fun _ => (1 : K)) heq
  rw [eval_substVars, eval_permPoly, eval_permPoly] at this
  set r : Fin n → K := fun k => if k = i0 then 2 else 1
  have row : (of fun i j => ∑ c, sandwich (transvection i0 i1 (1 : K)) 1 c (i, j) * 1) =
      of fun i j => r i * (of fun _ _ => (1 : K)) i j * 1 := by
    ext k l
    simp only [of_apply, sandwich, mul_one, Fintype.sum_prod_type, Matrix.one_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', mem_univ, if_true, r]
    by_cases hk : k = i0
    · subst hk
      simp [transvection, Matrix.one_apply, Matrix.single_apply, sum_add_distrib, hne]
      norm_num
    · simp [transvection, Matrix.one_apply, Matrix.single_apply, sum_add_distrib, hk, Ne.symm hk]
  rw [row, permanent_scale] at this
  have hr : ∏ i, r i = 2 := by
    simp [r, Finset.prod_ite_eq']
  have hP : (of fun _ _ => (1 : K) : Matrix (Fin n) (Fin n) K).permanent ≠ 0 := by
    simp only [Matrix.permanent, of_apply, prod_const_one, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.factorial_ne_zero n
  rw [hr] at this
  simp only [prod_const_one, mul_one] at this
  have : (2 - 1 : K) * (of fun _ _ => (1 : K) : Matrix (Fin n) (Fin n) K).permanent = 0 := by
    linear_combination this
  norm_num at this
  exact hP this

theorem detPoly_homogeneous : (detPoly K n).IsHomogeneous n := by
  rw [detPoly, det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h0 : (((Perm.sign σ : ℤ) : MvPolynomial (Cells n) K)).IsHomogeneous 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial (Cells n) K)]
    exact isHomogeneous_C _ _
  have := h0.mul (IsHomogeneous.prod univ (fun i => (X (σ i, i) : MvPolynomial (Cells n) K))
    (fun _ => 1) fun i _ => isHomogeneous_X K _)
  simpa using this

theorem permPoly_homogeneous : (permPoly K n).IsHomogeneous n := by
  rw [permPoly, Matrix.permanent]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have := IsHomogeneous.prod univ _ (fun _ => 1) fun i _ =>
    isHomogeneous_X K ((σ i, i) : Cells n)
  simpa using this

/-- Both sides of the orbit-closure question are forms of degree `d`. -/
theorem padded_homogeneous {m d : ℕ} (h : m < d) : (padded K h).IsHomogeneous d := by
  have := (isHomogeneous_X_pow (R := K) ((⟨m, h⟩, ⟨m, h⟩) : Cells d) (d - m)).mul
    ((permPoly_homogeneous (K := K) (n := m)).rename_isHomogeneous
      (f := fun p : Cells m => (Fin.castLE h.le p.1, Fin.castLE h.le p.2)))
  rw [Nat.sub_add_cancel h.le] at this
  exact this

lemma totalDegree_affine {d : ℕ} {V : Type*} [Fintype V] (A₀ : Matrix (Fin d) (Fin d) K)
    (A : V → Matrix (Fin d) (Fin d) K) : (affineMatrixPoly d A₀ A).totalDegree ≤ d := by
  rw [affineMatrixPoly, det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (((Perm.sign σ : ℤ) : MvPolynomial V K)).totalDegree = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial V K)]
    exact totalDegree_C _
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, _ ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => ?_
    _ = d := by simp
  refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_C]) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

/-- A representation of size `d` has degree at most `d`. -/
theorem totalDegree_le_dc {V : Type*} [Fintype V] (f : MvPolynomial V K) :
    (f.totalDegree : ℕ∞) ≤ dc f := by
  apply le_iInf
  rintro ⟨d, hd⟩
  obtain ⟨-, A₀, A, hA⟩ := id hd
  show (f.totalDegree : ℕ∞) ≤ (d : ℕ∞)
  rw [← hA]
  exact_mod_cast totalDegree_affine A₀ A

/-- **Calibration:** the determinant itself has determinantal complexity exactly `n`. -/
theorem dc_det (hn : 1 ≤ n) : dc (detPoly K n) = n := by
  apply le_antisymm
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := realize (K := K) (V := Cells n) (of fun i j => (X (i, j) : MvPolynomial (Cells n) K))
      (fun i j => coord _)
    rw [Fintype.card_fin] at h
    exact dc_le h
  · have hdeg : (detPoly K n).totalDegree = n :=
      detPoly_homogeneous.totalDegree (det_mvPolynomialX_ne_zero (Fin n) K)
    simpa [hdeg] using totalDegree_le_dc (detPoly K n)
end LeanGCT
