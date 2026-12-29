module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Characteristic polynomials of finite maps, and the counts that determine them. -/
@[expose] public section
namespace LeanGCT.Spectrum
open Matrix Polynomial Function

variable {X : Type} [Fintype X] [DecidableEq X]

theorem charpoly_roots (M : Matrix X X ℂ) :
    M.charpoly = (M.charpoly.roots.map fun r => Polynomial.X - C r).prod :=
  (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic

theorem det_shift (M : Matrix X X ℂ) (s : ℂ) :
    (aeval M (Polynomial.X - C s)).det = (M.charpoly.roots.map fun r => r - s).prod := by
  have e : aeval M (Polynomial.X - C s) = -(scalar X s - M) := by
    simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  have c : Multiset.card M.charpoly.roots = Fintype.card X := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  rw [e, det_neg, ← eval_charpoly, ← c]
  conv_lhs => rw [charpoly_roots M]
  generalize M.charpoly.roots = R
  rw [roots_multiset_prod_X_sub_C, eval_multiset_prod, Multiset.map_map]
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ] at ih ⊢
    rw [← ih]
    simp
    ring

theorem det_aeval (M : Matrix X X ℂ) (p : ℂ[X]) :
    (aeval M p).det = (M.charpoly.roots.map fun r => p.eval r).prod := by
  have c : Multiset.card M.charpoly.roots = Fintype.card X := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have h (R : Multiset ℂ) : (aeval M (R.map fun s => Polynomial.X - C s).prod).det =
      (M.charpoly.roots.map fun r => ((R.map fun s => Polynomial.X - C s).prod).eval r).prod := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a R ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, det_mul, eval_mul,
        Multiset.prod_map_mul]
      rw [ih, det_shift]
      simp
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, det_mul, h]
  simp only [eval_mul, Multiset.prod_map_mul, eval_C, aeval_C, Matrix.algebraMap_eq_diagonal,
    det_diagonal]
  simp [c]

/-- Traces of powers are power sums of the roots, with multiplicity. -/
theorem trace_pow (M : Matrix X X ℂ) (k : ℕ) :
    (M^k).trace = (M.charpoly.roots.map fun r => r^k).sum := by
  have e : (M^k).charpoly = ((M.charpoly.roots.map fun r => r^k).map
      fun r => Polynomial.X - C r).prod := by
    apply Polynomial.funext
    intro z
    have t : scalar X z - M^k = aeval M (C z - Polynomial.X^k) := by
      simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
    rw [eval_charpoly, t, det_aeval, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  rw [trace_eq_sum_roots_charpoly, e, roots_multiset_prod_X_sub_C]

theorem power_sums {A B : Multiset ℂ}
    (h : ∀ k : ℕ, (A.map fun r => r^k).sum = (B.map fun r => r^k).sum) : A = B := by
  have poly (p : ℂ[X]) : (A.map fun r => p.eval r).sum = (B.map fun r => p.eval r).sum := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, Multiset.sum_map_add, hp, hq]
    | monomial k a => simp only [eval_monomial, Multiset.sum_map_mul_left, h]
  ext z
  let U := (A + B).toFinset.erase z
  let p : ℂ[X] := ∏ w ∈ U, (Polynomial.X - C w)
  have pz : p.eval z ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm
  have zero (w : ℂ) (hw : w ∈ A + B) (hz : w ≠ z) : p.eval w = 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hz, Multiset.mem_toFinset.mpr hw⟩)
      (sub_self w)
  have pick (R : Multiset ℂ) (hR : ∀ w ∈ R, w ∈ A + B) :
      (R.map fun r => p.eval r).sum = R.count z * p.eval z := by
    have q : R.map (fun r => p.eval r) = R.map (fun r => if r = z then p.eval z else 0) :=
      Multiset.map_congr rfl fun w hw => by
        by_cases hz : w = z
        · simp [hz]
        · simp [hz, zero w (hR w hw) hz]
    rw [q]
    clear q hR
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a R ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      by_cases hz : a = z
      · simp [hz]; ring
      · simp [hz, Ne.symm hz]
  have e := poly p
  rw [pick A fun w hw => Multiset.mem_add.mpr (Or.inl hw),
    pick B fun w hw => Multiset.mem_add.mpr (Or.inr hw)] at e
  exact_mod_cast mul_right_cancel₀ pz e

/-- The matrix of composition with F. -/
def koopman (F : X → X) : Matrix X X ℂ := Matrix.of fun x y => if F x = y then 1 else 0

/-- The operator sends an observable u to u ∘ F. -/
theorem koopman_apply (F : X → X) (u : X → ℂ) : koopman F *ᵥ u = u ∘ F := by
  funext x
  simp [koopman, Matrix.mulVec, dotProduct]

theorem koopman_pow (F : X → X) (k : ℕ) : koopman F ^ k = koopman F^[k] := by
  induction k with
  | zero =>
    ext x y
    simp only [koopman, pow_zero, Matrix.one_apply, Matrix.of_apply, iterate_zero, id_eq]
    congr
  | succ k ih =>
    rw [pow_succ', ih]
    ext x y
    simp only [koopman, Matrix.mul_apply, Matrix.of_apply, iterate_succ_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr

def returns (F : X → X) (k : ℕ) : ℕ := (Finset.univ.filter fun x => F^[k] x = x).card

theorem koopman_trace (F : X → X) (k : ℕ) : (koopman F ^ k).trace = returns F k := by
  rw [koopman_pow]
  simp [koopman, returns, Matrix.trace, Finset.sum_boole]

/-- Equal spectra with multiplicity mean equally many returns after every time. -/
theorem charpoly_iff (F G : X → X) :
    (koopman F).charpoly = (koopman G).charpoly ↔ ∀ k, returns F k = returns G k := by
  constructor
  · intro h k
    have t := trace_pow (koopman F) k
    rw [h, ← trace_pow, koopman_trace, koopman_trace] at t
    exact_mod_cast t
  · intro h
    have e : (koopman F).charpoly.roots = (koopman G).charpoly.roots := power_sums fun k => by
      rw [← trace_pow, ← trace_pow, koopman_trace, koopman_trace, h k]
    rw [charpoly_roots (koopman F), charpoly_roots (koopman G), e]

/-! Comparing loops. -/
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem returns_le {F : X → X} {G : Y → Y} (h : X → Y) (m : Y → X)
    (step : ∀ x ∈ periodicPts F, h (F x) = G (h x))
    (back : ∀ x ∈ periodicPts F, m (h x) = F x) {k : ℕ} (hk : 0 < k) :
    returns F k ≤ returns G k := by
  have per {x : X} (hx : x ∈ periodicPts F) (j : ℕ) : F^[j] x ∈ periodicPts F := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [iterate_succ_apply']; exact (bijOn_periodicPts (f := F)).mapsTo ih
  have it {x : X} (hx : x ∈ periodicPts F) (j : ℕ) : h (F^[j] x) = G^[j] (h x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', step _ (per hx j), ih]
  have mem {x : X} (hx : x ∈ Finset.univ.filter fun x => F^[k] x = x) : x ∈ periodicPts F :=
    mk_mem_periodicPts hk (Finset.mem_filter.mp hx).2
  apply Finset.card_le_card_of_injOn h
  · intro x hx
    have e := it (mem hx) k
    rw [(Finset.mem_filter.mp hx).2] at e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm⟩
  · intro x hx y hy e
    apply (bijOn_periodicPts (f := F)).injOn (mem hx) (mem hy)
    rw [← back x (mem hx), ← back y (mem hy), e]

/-- AB and BA have the same loops. -/
theorem swap (A : X → Y) (B : Y → X) {k : ℕ} (hk : 0 < k) :
    returns (B ∘ A) k = returns (A ∘ B) k :=
  Nat.le_antisymm (returns_le A B (fun _ _ => rfl) (fun _ _ => rfl) hk)
    (returns_le B A (fun _ _ => rfl) (fun _ _ => rfl) hk)

omit [Fintype X] [DecidableEq X] in
/-- A quantity that never increases is constant along loops. -/
theorem constant {F : X → X} (w : X → ℕ) (mono : ∀ x ∈ periodicPts F, w (F x) ≤ w x)
    {x : X} (hx : x ∈ periodicPts F) : w (F x) = w x := by
  have all (j : ℕ) : F^[j] x ∈ periodicPts F ∧ w (F^[j+1] x) ≤ w (F x) := by
    induction j with
    | zero => exact ⟨hx, le_rfl⟩
    | succ j ih =>
      have p : F^[j+1] x ∈ periodicPts F := by
        rw [iterate_succ_apply']; exact (bijOn_periodicPts (f := F)).mapsTo ih.1
      refine ⟨p, le_trans ?_ ih.2⟩
      rw [iterate_succ_apply']
      exact mono _ p
  obtain ⟨k, hk, e⟩ := mem_periodicPts.mp hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have t := (all j).2
  rw [show 0 + j + 1 = j + 1 by omega] at e
  rw [show F^[j+1] x = x from e] at t
  exact Nat.le_antisymm (mono x hx) t

end LeanGCT.Spectrum
