module
public import LeanGCT.Patterns
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! For 0 < N < 2^r there is a cyclic binary word of length N whose words of r letters are
distinct. Take a generator g of the units of the field with 2^r elements and a nonzero linear
functional l. The word is l(c g), l(c g^2), ..., l(c g^N), with c chosen so that the next
r-1 letters repeat the first ones. -/
@[expose] public section
namespace LeanGCT.Patterns
open Wide

section
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

theorem recurrence (l : K →ₗ[ZMod 2] ZMod 2) (g z : K) {r : ℕ} (hr : Module.finrank (ZMod 2) K = r)
    (h : ∀ i < r, l (z * g^i) = 0) (i : ℕ) : l (z * g^i) = 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases c : i < r
    · exact h i c
    have int : IsIntegral (ZMod 2) g := IsIntegral.of_finite _ _
    have deg : (minpoly (ZMod 2) g).natDegree ≤ r := hr ▸ minpoly.natDegree_le g
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (deg.trans (Nat.le_of_not_lt c))
    have e := minpoly.aeval (ZMod 2) g
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic int).coeff_natDegree,
      one_smul] at e
    have e := congrArg (fun y => l (z * g^m * y)) e
    simp only [mul_add, map_add, mul_zero, map_zero, Finset.mul_sum, map_sum, mul_smul_comm,
      map_smul] at e
    rw [Finset.sum_eq_zero fun j hj => ?_, zero_add] at e
    · rw [pow_add, ← mul_assoc]; exact e
    · rw [mul_assoc, ← pow_add, ih (m+j) (by have := Finset.mem_range.mp hj; omega), smul_zero]

theorem determined (l : K →ₗ[ZMod 2] ZMod 2) (one : l 1 ≠ 0) {g : K} (gen : ∀ y : K, y ≠ 0 → ∃ i : ℕ, g^i = y)
    {z : K} {r : ℕ} (hr : Module.finrank (ZMod 2) K = r) (h : ∀ i < r, l (z * g^i) = 0) : z = 0 := by
  by_contra c
  obtain ⟨i,hi⟩ := gen z⁻¹ (inv_ne_zero c)
  have := recurrence l g z hr h i
  rw [hi, mul_inv_cancel₀ c] at this
  exact one this
end

theorem exists_distinct {r N : ℕ} (pos : 0 < N) (lt : N < 2^r) :
    ∃ C : ZMod N → Bool, Distinct r C := by
  have r0 : r ≠ 0 := by rintro rfl; simp at lt; omega
  have : NeZero N := ⟨pos.ne'⟩
  let K := GaloisField 2 r
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [GaloisField.card 2 r r0]; positivity)
  have : Fintype K := Fintype.ofFinite K
  have hr : Module.finrank (ZMod 2) K = r := GaloisField.finrank 2 r0
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have gen (y : K) (hy : y ≠ 0) : ∃ i : ℕ, (g:K)^i = y := by
    obtain ⟨i,hi⟩ := (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy)))
    exact ⟨i, by simpa using congrArg Units.val hi⟩
  have order : orderOf g = 2^r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 r r0]
  obtain ⟨l,one⟩ : ∃ l : K →ₗ[ZMod 2] ZMod 2, l 1 ≠ 0 := by
    by_contra no
    push Not at no
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1:K)).mp no)
  -- c with l(c g^j) = l(c g^(j+N)) for 0 < j < r
  obtain ⟨c,c0,hc⟩ : ∃ c : K, c ≠ 0 ∧ ∀ j, 0 < j → j < r → l (c * (g:K)^(j+N)) = l (c * (g:K)^j) := by
    by_cases full : N = 2^r - 1
    · refine ⟨1, one_ne_zero, fun j _ _ => ?_⟩
      have : (g:K)^N = 1 := by rw [full, ← order, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
      rw [pow_add, this, mul_one]
    · have ne : (g:K)^N - 1 ≠ 0 := by
        intro e
        have e : g^N = 1 := Units.ext (by simpa using sub_eq_zero.mp e)
        have := Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one e)
        omega
      let f : K →ₗ[ZMod 2] (Fin (r-1) → ZMod 2) :=
        LinearMap.pi fun j => l ∘ₗ LinearMap.mulRight (ZMod 2) ((g:K)^(j.val+1))
      have ker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
        rw [Module.finrank_fin_fun, hr]; omega)
      obtain ⟨z,hz,z0⟩ := (Submodule.ne_bot_iff _).mp ker
      refine ⟨z / ((g:K)^N - 1), div_ne_zero z0 ne, fun j j0 jr => ?_⟩
      have := congrFun (LinearMap.mem_ker.mp hz) ⟨j-1, by omega⟩
      have : l (z * (g:K)^(j-1+1)) = 0 := this
      rw [Nat.sub_add_cancel j0] at this
      rw [← sub_eq_zero, ← map_sub, ← this]
      congr 1
      field_simp
      ring
  let b (j : ℕ) : Bool := decide (l (c * (g:K)^j) ≠ 0)
  have wrap : ∀ J, J < N + r - 1 → b (J % N + 1) = b (J + 1) := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
      intro hJ
      by_cases s : J < N
      · rw [Nat.mod_eq_of_lt s]
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt s)
        rw [Nat.add_mod_right, ih j (by omega) (by omega)]
        simp only [b]
        rw [show j + N + 1 = (j+1) + N by omega, hc (j+1) (by omega) (by omega)]
  refine ⟨fun a => b (a.val + 1), fun x y h => ?_⟩
  have same : ∀ u v : ZMod 2, decide (u ≠ 0) = decide (v ≠ 0) → u = v := by decide
  have val (x : ZMod N) (t : ℕ) (ht : t < r) : b ((x + (t:ℕ)).val + 1) = b (x.val + t + 1) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    exact wrap _ (by have := x.val_lt; omega)
  have z := determined l one gen (z := c * (g:K)^(x.val+1) - c * (g:K)^(y.val+1)) hr fun t ht => by
    have e : b ((x + (t:ℕ)).val + 1) = b ((y + (t:ℕ)).val + 1) := h t ht
    rw [val x t ht, val y t ht] at e
    have e := same _ _ e
    rw [sub_mul, map_sub, sub_eq_zero, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    convert e using 4 <;> omega
  have z := mul_left_cancel₀ c0 (sub_eq_zero.mp z)
  have z : g^(x.val+1) = g^(y.val+1) := Units.ext (by simpa using z)
  rw [pow_succ, pow_succ] at z
  have z := mul_right_cancel z
  exact ZMod.val_injective N (pow_injOn_Iio_orderOf
    (by rw [Set.mem_Iio, order]; have := x.val_lt; omega)
    (by rw [Set.mem_Iio, order]; have := y.val_lt; omega) z)

/-- The growth law. If A is a complete set of widths for the rules that read k cells, every
positive N below 2^((k-2)/2) divides some width in A. -/
theorem every_divisor {k : ℕ} {A : Set ℕ} (pos : ∀ n ∈ A, 0 < n) (h : Complete k A) {N : ℕ}
    (hN : 0 < N) (lt : N < 2^((k-2)/2)) : ∃ n ∈ A, N ∣ n := by
  have r0 : 0 < (k-2)/2 := by
    by_contra c
    rw [show (k-2)/2 = 0 by omega] at lt; omega
  by_cases one : N = 1
  · obtain ⟨n,hn,-⟩ := reaches (by omega) pos h
    exact ⟨n, hn, one ▸ one_dvd n⟩
  · obtain ⟨C,d⟩ := exists_distinct hN lt
    exact forces r0 (by omega) d (by omega) pos h

/-- The largest width needed grows at least exponentially. -/
theorem exponential {k : ℕ} (hk : 4 ≤ k) {A : Set ℕ} (pos : ∀ n ∈ A, 0 < n) (h : Complete k A) :
    ∃ n ∈ A, 2^((k-2)/2) - 1 ≤ n := by
  have : 2^1 ≤ 2^((k-2)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨n,hn,d⟩ := every_divisor pos h (N := 2^((k-2)/2) - 1) (by omega) (by omega)
  exact ⟨n, hn, Nat.le_of_dvd (pos n hn) d⟩

end LeanGCT.Patterns
