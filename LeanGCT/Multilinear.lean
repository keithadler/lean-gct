module
public import LeanGCT.Circuit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit
open MvPolynomial Finset
variable {V : Type}

/-- Individual degree at most one, allowing a constant term. -/
def IsMultilinear (p : MvPolynomial V ℤ) : Prop := ∀ i, p.degreeOf i ≤ 1

/-- Replace each positive exponent by one, retaining the coefficient. -/
def multilinearize (p : MvPolynomial V ℤ) : MvPolynomial V ℤ :=
  ∑ d ∈ p.support, C (p.coeff d) * ∏ i ∈ d.support, X i

theorem multilinearize_degree (p : MvPolynomial V ℤ) :
    IsMultilinear (multilinearize p) := by
  classical
  intro i
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun d _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le i _ _).trans ?_)
  simp [degreeOf_X]; split <;> simp

theorem multilinearize_eval (p : MvPolynomial V ℤ) (a : V → Bool) :
    eval (liftBit ∘ a) (multilinearize p) = eval (liftBit ∘ a) p := by
  rw [multilinearize, map_sum, eval_eq _ p]
  refine sum_congr rfl fun d _ => ?_
  rw [map_mul, eval_C, map_prod]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h := Finsupp.mem_support_iff.mp hi
  rw [eval_X, Function.comp_apply]
  cases a i <;> simp [liftBit, h]

/-- A nonzero squarefree polynomial is detected by the characteristic vector
of a monomial with minimal support. No finiteness assumption on V is needed. -/
theorem multilinear_zero {p : MvPolynomial V ℤ} (hp : IsMultilinear p)
    (h : ∀ a : V → Bool, eval (liftBit ∘ a) p = 0) : p = 0 := by
  classical
  by_contra hn
  obtain ⟨d,hd,hmin⟩ := exists_min_image p.support (fun m => m.support.card)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hn))
  let a : V → Bool := fun i => decide (i ∈ d.support)
  have he := h a
  rw [eval_eq, sum_eq_single_of_mem d hd] at he
  · have prod_one : (∏ i ∈ d.support, (liftBit ∘ a) i ^ d i) = 1 := by
      exact prod_eq_one fun i hi => by simp [a,Finsupp.mem_support_iff.mp hi,liftBit]
    rw [prod_one,mul_one] at he
    exact (mem_support_iff.mp hd) he
  · intro m hm hne
    have outside : ¬ m.support ⊆ d.support := by
      intro hsub
      have eq := eq_of_subset_of_card_le hsub (hmin m hm)
      apply hne
      ext i
      have hm' := degreeOf_le_iff.mp (hp i) m hm
      have hd' := degreeOf_le_iff.mp (hp i) d hd
      have hi : m i ≠ 0 ↔ d i ≠ 0 := by
        rw [← Finsupp.mem_support_iff, eq, Finsupp.mem_support_iff]
      omega
    obtain ⟨i,hi,ho⟩ := not_subset.mp outside
    simp at ho
    rw [prod_eq_zero hi (by simp [a,ho,liftBit,Finsupp.mem_support_iff.mp hi]), mul_zero]

theorem multilinear_unique {p q : MvPolynomial V ℤ} (hp : IsMultilinear p)
    (hq : IsMultilinear q)
    (h : ∀ a : V → Bool, eval (liftBit ∘ a) p = eval (liftBit ∘ a) q) : p = q := by
  apply sub_eq_zero.mp
  refine multilinear_zero ?_ (fun a => by rw [map_sub, h a, sub_self])
  intro i
  rw [sub_eq_add_neg, ← neg_one_mul q, ← map_one (C : ℤ →+* MvPolynomial V ℤ), ← map_neg]
  exact (degreeOf_add_le i _ _).trans (max_le (hp i) ((degreeOf_C_mul_le _ _ _).trans (hq i)))

theorem multilinear_correct (c : Expr V) (a : V → Bool) :
    eval (liftBit ∘ a) (multilinearize c.poly) = liftBit (c.run a) := by
  rw [multilinearize_eval, correct]

theorem circuit_unique (c : Expr V) :
    ∃! p : MvPolynomial V ℤ, IsMultilinear p ∧
      ∀ a : V → Bool, eval (liftBit ∘ a) p = liftBit (c.run a) := by
  refine ⟨multilinearize c.poly, ⟨multilinearize_degree _,multilinear_correct c⟩, ?_⟩
  exact fun p hp => multilinear_unique hp.1 (multilinearize_degree _) fun a =>
    (hp.2 a).trans (multilinear_correct c a).symm

end LeanGCT.Circuit
