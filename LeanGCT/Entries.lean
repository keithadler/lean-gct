module
/- The product differentiation argument below adapts detPoly_hessian_entry
from futurepaul/bitcoinmath, Apache-2.0 (see Determinant.lean), dropping signs. -/
public import LeanGCT.Determinant
public import LeanGCT.Counting
@[expose] public section
noncomputable section
namespace LeanGCT
open Finset MvPolynomial Matrix Equiv
variable {K : Type*} [Field K] {n : ℕ}
local notation "I" => Fin n
local notation "P" => Equiv.Perm (Fin n)

def permPoly (K : Type*) [Field K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) K)).permanent

lemma entry (x : I × I → K) (i j k l : I) :
    hessianMatrix (permPoly K n) x (i,j) (k,l) =
      if i = k ∨ j = l then 0 else ∑ σ : P, if σ j = i ∧ σ l = k then
        ∏ u ∈ (univ.erase j).erase l, x (σ u,u) else 0 := by
  simp only [hessianMatrix, Matrix.of_apply, permPoly, Matrix.permanent, map_sum]
  have hstep : ∀ σ : P,
      MvPolynomial.eval x (pderiv (i,j) (pderiv (k,l)
        (∏ t : I, X (σ t,t)))) =
      if i = k ∨ j = l then 0 else if σ j = i ∧ σ l = k then
        ∏ u ∈ (univ.erase j).erase l, x (σ u,u) else 0 := by
    intro σ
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
          rw [hz, map_zero]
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
  simp only [hstep]
  by_cases h : i = k ∨ j = l <;> simp [h]

def point (K : Type*) [Field K] (o : I) (q : I × I) : K :=
  1 - if q = (o,o) then (n : K) else 0

lemma point_prod (o : I) (s : Finset I) (σ : P) :
    (∏ t ∈ s, point K o (σ t,t)) = 1 - if o ∈ s ∧ σ o = o then (n : K) else 0 := by
  by_cases h : o ∈ s
  · rw [prod_eq_single_of_mem o h]
    · simp [point,h]
    · intro t _ ht; simp [point,ht]
  · simp only [h, false_and, ite_false, sub_zero]
    exact prod_eq_one fun t ht => by simp [point, show t ≠ o from fun e => h (e ▸ ht)]

variable [CharZero K]

lemma point_zero (o : I) : MvPolynomial.eval (point K o) (permPoly K n) = 0 := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt o.isLt))
  simp only [permPoly, permanent, map_sum, map_prod, of_apply, eval_X, point_prod,
    mem_univ, true_and, sum_sub_distrib]
  have h := congrArg (fun z : K => z * n) (oneImage (K := K) o o)
  simp only [sum_mul, ite_mul, one_mul, zero_mul, mass, div_mul_cancel₀ _ hn] at h
  rw [h]
  simp

def innerMass (K : Type*) [Field K] (n : ℕ) : K :=
  pairMass K n - (pairMass K n / ((n : K) - 2)) * n

lemma point_entry (o i j k l : I) :
    hessianMatrix (permPoly K n) (point K o) (i,j) (k,l) =
      if i = k ∨ j = l then 0 else
      if o = i ∨ o = j ∨ o = k ∨ o = l then pairMass K n else innerMass K n := by
  rw [entry]
  split
  · rfl
  next h =>
    push Not at h
    simp only [point_prod, mem_erase, mem_univ, and_true]
    split
    next he =>
      rw [← twoImages i j k l h.1 h.2]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs with hs ht
      · exfalso
        have a : o ≠ i := fun e => ht.1.2 (σ.injective (ht.2.trans (e.trans hs.1.symm)))
        have b : o ≠ k := fun e => ht.1.1 (σ.injective (ht.2.trans (e.trans hs.2.symm)))
        tauto
      · simp
      · rfl
    next he =>
      push Not at he
      obtain ⟨a,c,b,d⟩ := he
      have hn : 2 < n := by omega
      have hn' : (n : K) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
      have ht := threeImages (K := K) i j k l o h.1 h.2 a b c d
      rw [innerMass, ← (eq_div_iff hn').mpr ((mul_comm _ _).trans ht),
        ← twoImages i j k l h.1 h.2, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun σ _ => ?_
      by_cases x : σ o = o <;> by_cases y : σ j = i ∧ σ l = k <;> simp [x,y,c,d]
end LeanGCT
