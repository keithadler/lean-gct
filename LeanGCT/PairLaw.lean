module
public import LeanGCT.Rule30
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset Filter Topology

abbrev Shape := Bool → Bool → Bool
abbrev Pair := Bool × Bool × Bool

/-- Record the three differences from the 00 corner. -/
def code (f : Shape) : Pair :=
  (f false false ^^ f true false, f false false ^^ f false true,
   f false false ^^ f true true)

theorem code_iff (f g : Shape) :
    code f = code g ↔ f = g ∨ f = fun x y => !(g x y) := by
  revert f g
  decide

/-- Positions from -t through t. The two axis bits are overwritten,
so averaging over them simply repeats each background equally often. -/
abbrev Row (t : ℕ) := Fin (2*t+1) → Bool

def rowAt (t : ℕ) (a : Row t) (j : ℤ) : Bool :=
  if h : 0 ≤ j+t ∧ j+t ≤ 2*(t : ℤ) then a ⟨(j+t).toNat, by omega⟩ else false

def outcome (t : ℕ) (a : Row t) := code (centerTable t (rowAt t a))

def mass (t : ℕ) (k : Pair) : ℝ :=
  (∑ a : Row t, if outcome t a = k then (1 : ℝ) else 0) / Fintype.card (Row t)

theorem total (t : ℕ) : ∑ k, mass t k = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp

/-- Count two draws independently, including the possibility of identical rows. -/
def collision (t : ℕ) : ℝ :=
  (∑ a : Row t, ∑ b : Row t, if outcome t a = outcome t b then (1 : ℝ) else 0) /
    (Fintype.card (Row t) : ℝ)^2

theorem collision_eq (t : ℕ) : collision t = ∑ k, (mass t k)^2 := by
  unfold mass collision
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset Pair))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [eq_comm]

theorem excess (t : ℕ) :
    collision t - 1/8 = ∑ k, (mass t k - 1/8)^2 := by
  rw [collision_eq]
  have e (x : ℝ) : (x - 1/8)^2 = x^2 - (1/4)*x + 1/64 := by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total, sum_const, card_univ]
  norm_num [Pair]
  ring

theorem deviation (t : ℕ) (k : Pair) :
    |mass t k - 1/8| ≤ Real.sqrt (collision t - 1/8) := by
  rw [excess, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (mass t i - 1/8)^2)
    (fun i _ => sq_nonneg _) (mem_univ k))

/-- The center-pair conjecture for Rule 30, stated using the exact law. -/
def UniformLimit : Prop :=
  ∀ k : Pair, Tendsto (fun t => mass t k) atTop (𝓝 (1/8))

theorem uniform_iff_collision :
    UniformLimit ↔ Tendsto collision atTop (𝓝 (1/8)) := by
  constructor
  · intro h
    have hc := tendsto_finsetSum (f := fun k t => (mass t k)^2)
      (a := fun _ => (1/8 : ℝ)^2) univ (fun i _ => (h i).pow 2)
    have e : (∑ _ : Pair, (1/8 : ℝ)^2) = 1/8 := by norm_num [Pair]
    rw [e] at hc
    simpa only [← collision_eq] using hc
  · intro h k
    have hs : Tendsto (fun t => Real.sqrt (collision t - 1/8)) atTop (𝓝 0) := by
      simpa using (h.sub (tendsto_const_nhds (x := (1/8 : ℝ)))).sqrt
    have hz : Tendsto (fun t => mass t k - 1/8) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      exact squeeze_zero (fun _ => abs_nonneg _) (fun t => deviation t k) hs
    simpa using hz.add (tendsto_const_nhds (x := (1/8 : ℝ)))

/-! The seven remaining correlations. Each mask selects a parity of
the three XOR differences. A one- or two-bit mask compares two corners.
The three-bit mask measures the parity of all four corners. -/

def zeroMask : Pair := (false, false, false)

def parity (m k : Pair) : Bool :=
  (m.1 && k.1) ^^ (m.2.1 && k.2.1) ^^ (m.2.2 && k.2.2)

def sign (m k : Pair) : ℝ := if parity m k then -1 else 1

theorem orthogonal (i j : Pair) :
    ∑ m, sign m i * sign m j = if i = j then 8 else 0 := by
  suffices h : ∀ i j : Pair, (∑ m : Pair,
      (if parity m i then (-1 : ℤ) else 1) * (if parity m j then (-1 : ℤ) else 1))
      = if i = j then 8 else 0 by
    unfold sign
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero] using congrArg (Int.cast (R := ℝ)) (h i j)
  decide

def bias (t : ℕ) (m : Pair) : ℝ := ∑ k, mass t k * sign m k

theorem bias_as_average (t : ℕ) (m : Pair) :
    bias t m = (∑ a : Row t, sign m (outcome t a)) / Fintype.card (Row t) := by
  unfold bias mass
  simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem zero_bias_value (t : ℕ) : bias t zeroMask = 1 := by
  simpa [bias, sign, parity, zeroMask] using total t

theorem inversion (t : ℕ) (i : Pair) :
    ∑ m, bias t m * sign m i = mass t i * 8 := by
  unfold bias
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp

theorem energy (t : ℕ) : ∑ m, (bias t m)^2 = 8 * collision t := by
  calc
    _ = ∑ m, ∑ k, mass t k * (bias t m * sign m k) := by
      apply sum_congr rfl
      intro m _
      simp_rw [mul_left_comm (mass t _) (bias t m), ← mul_sum]
      rw [sq]
      rfl
    _ = _ := by
      rw [sum_comm, collision_eq, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum, inversion]
      ring

theorem seven_squares (t : ℕ) :
    ∑ m ∈ univ.erase zeroMask, (bias t m)^2 = 8 * (collision t - 1/8) := by
  have h := energy t
  rw [← add_sum_erase _ _ (mem_univ zeroMask), zero_bias_value] at h
  linarith

theorem uniform_iff_bias :
    UniformLimit ↔ ∀ m ≠ zeroMask, Tendsto (fun t => bias t m) atTop (𝓝 0) := by
  rw [uniform_iff_collision]
  constructor
  · intro h m hm
    have hs : Tendsto (fun t => Real.sqrt (8 * (collision t - 1/8))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (8 : ℝ))).mul
        (h.sub (tendsto_const_nhds (x := (1/8 : ℝ))))).sqrt
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ => abs_nonneg _) ?_ hs
    intro t
    change |bias t m| ≤ _
    rw [← Real.sqrt_sq_eq_abs, ← seven_squares]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (bias t i)^2)
      (fun i _ => sq_nonneg _) (mem_erase.mpr ⟨hm, mem_univ m⟩))
  · intro h
    have hs := tendsto_finsetSum (f := fun m t => (bias t m)^2)
      (a := fun _ => (0 : ℝ)^2) (univ.erase zeroMask)
      (fun m hm => (h m (mem_erase.mp hm).1).pow 2)
    have e (t : ℕ) : (∑ m ∈ univ.erase zeroMask, (bias t m)^2) / 8 + 1/8 =
        collision t := by rw [seven_squares]; ring
    have he := (hs.div_const 8).add (tendsto_const_nhds (x := (1/8 : ℝ)))
    simp only [e] at he
    simpa using he

end LeanGCT.Circuit.PairLaw
