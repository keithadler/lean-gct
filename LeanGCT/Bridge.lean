module
public import LeanGCT.Orbit
public import LeanGCT.Small
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Roots

/-! From determinantal complexity to orbit closures.

GCT asks whether the padded permanent lies in the orbit closure of the determinant.
This file proves the direction that makes that question matter: a small exact
determinantal representation puts the padded permanent inside the closure. So the
`GCT` conjecture in `Orbit.lean` implies superpolynomial determinantal complexity. -/

@[expose] public section
noncomputable section
namespace LeanGCT
open Matrix MvPolynomial Finset

section Closure
variable {K I : Type*} [Field K] [DecidableEq I] [Fintype I]

/-- Any linear substitution of variables, invertible or not. -/
def substVars (M : Matrix I I K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval fun j => ∑ i, C (M i j) * X i

omit [DecidableEq I] in
lemma eval_substVars (M : Matrix I I K) (f : MvPolynomial I K) (x : I → K) :
    eval x (substVars M f) = eval (fun j => ∑ i, M i j * x i) f := by
  have hc : (aeval x).comp (substVars M) = aeval (fun j => ∑ i, M i j * x i) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [substVars, map_sum, mul_comm]
  have := DFunLike.congr_fun hc f
  rw [AlgHom.comp_apply] at this
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact this

/-- The closure of an orbit contains every degeneration `M · f`, singular `M` included.
The proof moves along the line `M + t` through invertible matrices. -/
theorem subst_mem_closure [Infinite K] (M : Matrix I I K) (f : MvPolynomial I K) :
    substVars M f ∈ orbitClosure f := by
  intro q hq
  let R := Polynomial K
  let Mt : Matrix I I R := charmatrix (-M)
  let F : MvPolynomial I R :=
    eval₂ ((MvPolynomial.C).comp Polynomial.C) (fun j => ∑ i, C (Mt i j) * X i) f
  let Φ : R := eval₂ Polynomial.C (fun m => F.coeff m) q
  have spec (t : K) : Polynomial.eval t Φ =
      eval (fun m => (substVars (Mt.map (Polynomial.evalRingHom t)) f).coeff m) q := by
    have h1 : Polynomial.eval t Φ =
        eval₂ ((Polynomial.evalRingHom t).comp Polynomial.C)
          (fun m => Polynomial.evalRingHom t (F.coeff m)) q := by
      simp only [Φ, ← Polynomial.coe_evalRingHom]
      exact hom_eval₂ _ _ _ _
    rw [h1]
    have h2 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext; simp
    rw [h2]
    congr 1
    funext m
    have hF : MvPolynomial.map (Polynomial.evalRingHom t) F =
        substVars (Mt.map (Polynomial.evalRingHom t)) f := by
      show MvPolynomial.map (Polynomial.evalRingHom t)
          (eval₂ ((MvPolynomial.C).comp Polynomial.C) (fun j => ∑ i, C (Mt i j) * X i) f) =
        aeval (R := K) (fun j => ∑ i, C ((Mt.map (Polynomial.evalRingHom t)) i j) * X i) f
      rw [eval₂_comp_left, aeval_def]
      congr 1
      · ext a; simp
      · funext j; simp [map_sum]
    rw [← coeff_map, hF]
  have key : Φ * Mt.det = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases ht : Polynomial.eval t Mt.det = 0
    · rw [ht, mul_zero]
    have hdet : (Mt.map (Polynomial.evalRingHom t)).det ≠ 0 := by
      have e : Polynomial.evalRingHom t Mt.det = (Mt.map (Polynomial.evalRingHom t)).det :=
        RingHom.map_det _ _
      rw [← e]; simpa using ht
    let u : (Matrix I I K)ˣ := Matrix.nonsingInvUnit _ (isUnit_iff_ne_zero.mpr hdet)
    have := hq u
    rw [spec t]
    have hu : u.val = Mt.map (Polynomial.evalRingHom t) := rfl
    simp only [← hu]
    rw [show substVars u.val f = changeVars u f from rfl, this, zero_mul]
  have hP : Mt.det ≠ 0 := by
    have := (charpoly_monic (-M)).ne_zero
    exact this
  have hΦ : Φ = 0 := (mul_eq_zero.mp key).resolve_right hP
  have := spec 0
  rw [hΦ, Polynomial.eval_zero] at this
  have hM : Mt.map (Polynomial.evalRingHom 0) = M := by
    ext i j
    show Polynomial.evalRingHom 0 ((charmatrix (-M)) i j) = M i j
    rw [charmatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hM] at this
  exact this.symm
end Closure

section Bridge
variable {K : Type*} [Field K]

lemma eval_permPoly {n : ℕ} (x : Fin n × Fin n → K) :
    eval x (permPoly K n) = (Matrix.of fun i j => x (i, j)).permanent := by
  simp [permPoly, Matrix.permanent, map_sum, map_prod]

lemma eval_affine {d : ℕ} {V : Type*} [Fintype V] (A₀ : Matrix (Fin d) (Fin d) K)
    (A : V → Matrix (Fin d) (Fin d) K) (y : V → K) :
    eval y (affineMatrixPoly d A₀ A) = (Matrix.of fun i j => A₀ i j + ∑ v, A v i j * y v).det := by
  rw [affineMatrixPoly, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Where the permanent's variables sit inside the `d × d` grid. -/
def emb {m d : ℕ} (h : m < d) (p : Cells m) : Cells d :=
  (Fin.castLE h.le p.1, Fin.castLE h.le p.2)

lemma emb_injective {m d : ℕ} (h : m < d) : Function.Injective (emb h) := by
  rintro ⟨a, b⟩ ⟨c, e⟩ hx
  simp only [emb, Prod.mk.injEq, Fin.castLE_inj] at hx
  rw [hx.1, hx.2]

lemma emb_ne {m d : ℕ} (h : m < d) (p : Cells m) : emb h p ≠ (⟨m, h⟩, ⟨m, h⟩) := by
  intro hx
  have := congrArg (fun c : Cells d => (c.1 : ℕ)) hx
  simp [emb] at this
  omega

/-- The substitution that homogenizes an affine representation with the padding variable. -/
def homog {m d : ℕ} (h : m < d) (A₀ : Matrix (Fin d) (Fin d) K) (A : Cells m → Matrix (Fin d) (Fin d) K) :
    Matrix (Cells d) (Cells d) K :=
  fun c ij => (if c = (⟨m, h⟩, ⟨m, h⟩) then A₀ ij.1 ij.2 else 0) +
    ∑ v, if emb h v = c then A v ij.1 ij.2 else 0

lemma eval_padded {m d : ℕ} (h : m < d) (x : Cells d → K) :
    eval x (padded K h) = x (⟨m, h⟩, ⟨m, h⟩) ^ (d - m) * eval (x ∘ emb h) (permPoly K m) := by
  simp only [padded, map_mul, map_pow, eval_X, eval_rename]
  rfl

/-- **Homogenization.** An exact representation of size `d` writes the padded permanent
as a linear substitution into the `d × d` determinant. -/
theorem padded_eq_subst [Infinite K] {m d : ℕ} (h : m < d) (A₀ : Matrix (Fin d) (Fin d) K)
    (A : Cells m → Matrix (Fin d) (Fin d) K) (hA : affineMatrixPoly d A₀ A = permPoly K m) :
    substVars (homog h A₀ A) (detPoly K d) = padded K h := by
  set z : Cells d := (⟨m, h⟩, ⟨m, h⟩)
  have lin (x : Cells d → K) (i j : Fin d) :
      ∑ c, homog h A₀ A c (i, j) * x c = A₀ i j * x z + ∑ v, A v i j * x (emb h v) := by
    simp only [homog, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_mul]
    rw [Finset.sum_ite_eq' univ z, ite_eq_left (mem_univ _), sum_comm]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq univ (emb h v), ite_eq_left (mem_univ _)]
  have evalDet (x : Cells d → K) : eval x (substVars (homog h A₀ A) (detPoly K d)) =
      (Matrix.of fun i j => A₀ i j * x z + ∑ v, A v i j * x (emb h v)).det := by
    rw [eval_substVars, detPoly, RingHom.map_det]
    congr 1
    ext i j
    simp [lin]
  apply mul_left_cancel₀ (X_ne_zero z : (X z : MvPolynomial (Cells d) K) ≠ 0)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_mul, eval_X, evalDet, eval_padded]
  by_cases hz : x z = 0
  · rw [hz, zero_mul, zero_mul]
  congr 1
  have scaled : (Matrix.of fun i j => A₀ i j * x z + ∑ v, A v i j * x (emb h v)) =
      x z • Matrix.of fun i j => A₀ i j + ∑ v, A v i j * (x (emb h v) / x z) := by
    ext i j
    rw [Matrix.smul_apply, of_apply, of_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun v _ => ?_
      field_simp
  rw [scaled, det_smul, Fintype.card_fin, ← eval_affine A₀ A (fun v => x (emb h v) / x z), hA,
    eval_permPoly, eval_permPoly]
  have : (Matrix.of fun i j => x (emb h (i, j)) / x z) =
      (x z)⁻¹ • Matrix.of fun i j => (x ∘ emb h) (i, j) := by
    ext i j
    simp [div_eq_inv_mul]
  rw [this, permanent_smul, Fintype.card_fin, ← mul_assoc, inv_pow, ← pow_sub₀ _ hz h.le]

/-- A representation of size `d` puts the padded permanent in the closure of the
`d × d` determinant's orbit. -/
theorem exact_mem_closure [Infinite K] {m d : ℕ} (h : m < d)
    (hd : HasExactDet d (permPoly K m)) : padded K h ∈ orbitClosure (detPoly K d) := by
  obtain ⟨-, A₀, A, hA⟩ := hd
  rw [← padded_eq_subst h A₀ A hA]
  exact subst_mem_closure _ _

/-- Orbit-closure separation at sizes `(m, d)` rules out exact representations of size `d`. -/
theorem separation_dc [Infinite K] {m d : ℕ} (h : m < d) (hs : Separation K h) :
    ¬ HasExactDet d (permPoly K m) := fun hd => hs (exact_mem_closure h hd)

/-- **The GCT conjecture implies superpolynomial determinantal complexity.** -/
theorem gct_dc [CharZero K] (hG : GCT K) (k : ℕ) (hk : 1 ≤ k) :
    ∃ N, ∀ m ≥ N, ((m ^ k : ℕ) : ℕ∞) < dc (permPoly K m) := by
  obtain ⟨N, hN⟩ := hG k hk
  refine ⟨max N 3, fun m hm => ?_⟩
  by_contra hlt
  simp only [not_lt] at hlt
  have ex : ∃ d, HasExactDet d (permPoly K m) := by
    by_contra hno
    simp only [not_exists] at hno
    have : dc (permPoly K m) = ⊤ := by
      unfold dc
      have : IsEmpty {d // HasExactDet d (permPoly K m)} := ⟨fun d => hno d.1 d.2⟩
      exact iInf_of_empty _
    rw [this] at hlt
    exact absurd hlt (by simp)
  classical
  have hfind := dc_eq_find _ ex
  set d := Nat.find ex
  have hd : HasExactDet d (permPoly K m) := Nat.find_spec ex
  have hle : d ≤ m ^ k := by
    rw [hfind] at hlt; exact_mod_cast hlt
  by_cases hdm : d ≤ m
  · have := mignon_ressayre (K := K) (show 2 ≤ m by omega) hd
    have : m * m ≤ 2 * m := le_trans this (by omega)
    have : m ≤ 2 := by nlinarith
    omega
  · simp only [not_le] at hdm
    exact separation_dc hdm (hN m (by omega) d hle hdm) hd
end Bridge
end LeanGCT
