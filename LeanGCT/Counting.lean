module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace LeanGCT
open Finset Equiv
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
local notation "I" => Fin n
local notation "P" => Equiv.Perm (Fin n)

/- Conditioning a weighted permutation sum on one more image.
Swapping two unused values leaves the prior weights unchanged. -/
omit [CharZero K] in
lemma condition (W : P → K) (s : Finset I) (j i : I) (_hi : i ∈ s)
    (hs : ∀ σ, σ j ∉ s → W σ = 0)
    (hW : ∀ k ∈ s, ∀ σ : P, W (Equiv.swap i k * σ) = W σ) :
    (s.card : K) * (∑ σ : P, if σ j = i then W σ else 0) = ∑ σ, W σ := by
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ k ∈ s, ∑ σ : P, if σ j = k then W σ else 0 := by
      refine sum_congr rfl fun k hk => Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i k)) _ _ fun σ => ?_
      change _ = if (Equiv.swap i k * σ) j = k then W (Equiv.swap i k * σ) else 0
      rw [hW k hk, Perm.mul_apply]
      simp [← (Equiv.swap i k).eq_symm_apply]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      by_cases h : σ j ∈ s
      · simp [h]
      · simp [hs σ h]

def mass (K : Type*) [Field K] (n : ℕ) : K := (Fintype.card (Perm (Fin n)) : K) / n

lemma oneImage (i j : I) :
    (∑ σ : P, if σ j = i then (1 : K) else 0) = mass K n := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  simpa using condition (fun _ => (1 : K)) univ j i (mem_univ _) (by simp) (by simp)

def pairMass (K : Type*) [Field K] (n : ℕ) : K := mass K n / (n - 1 : K)

lemma twoImages (i j k l : I) (hi : i ≠ k) (hj : j ≠ l) :
    (∑ σ : P, if σ j = i ∧ σ l = k then (1 : K) else 0) = pairMass K n := by
  have hn : 1 < n := by omega
  have hn' : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  apply (eq_div_iff hn').mpr
  rw [mul_comm, ← oneImage (K := K) k l]
  have h := condition (fun σ : P => if σ l = k then (1 : K) else 0)
    (univ.erase k) j i (by simp [hi]) (by
      intro σ hh
      simp at hh
      simp [← hh, hj.symm]) (by
      intro r hr σ
      simp at hr
      simp only [Perm.mul_apply, ← (Equiv.swap i r).eq_symm_apply]
      simp [Equiv.swap_apply_of_ne_of_ne hi.symm (Ne.symm hr)])
  simpa [card_erase_of_mem, Nat.cast_sub (show 1 ≤ n by omega), ← ite_and] using h

lemma threeImages (i j k l o : I) (hi : i ≠ k) (hj : j ≠ l)
    (a : o ≠ i) (b : o ≠ k) (c : o ≠ j) (d : o ≠ l) :
    ((n : K) - 2) * (∑ σ : P, if σ o = o ∧ σ j = i ∧ σ l = k then (1 : K) else 0) =
      pairMass K n := by
  rw [← twoImages i j k l hi hj]
  have h := condition (fun σ : P => if σ j = i ∧ σ l = k then (1 : K) else 0)
    ((univ.erase i).erase k) o o (by simp [a,b]) (by
      intro σ hh
      simp at hh
      split_ifs with he
      · exfalso
        simp [← he.1, ← he.2, c,d] at hh
      · rfl) (by
      intro r hr σ
      simp at hr
      simp only [Perm.mul_apply, ← (Equiv.swap o r).eq_symm_apply]
      simp [Equiv.swap_apply_of_ne_of_ne a.symm (Ne.symm hr.2),
        Equiv.swap_apply_of_ne_of_ne b.symm (Ne.symm hr.1)])
  rw [card_erase_of_mem (by simp [hi.symm]), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
  simp only [Nat.cast_one, ← ite_and] at h
  convert h using 2
  linear_combination
end LeanGCT
