module
public import LeanGCT.LeftEnergy

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset Filter Topology

theorem cond_avg (t : ℕ) (m : Pair) : avg t (cond t m) = bias t m := by
  unfold avg cond
  rw [mean_preserves_sum, bias_as_average]

/-- The variation across fixed right sides of each signed conditional mean. -/
def variation (t : ℕ) (m : Pair) : ℝ :=
  avg t (fun a => (cond t m a - bias t m)^2)

theorem variation_eq (t : ℕ) (m : Pair) :
    variation t m = moment t m - (bias t m)^2 := by
  have hs (f g : Row t → ℝ) :
      avg t (fun a => f a - g a) = avg t f - avg t g := by
    simp only [avg, sum_sub_distrib, sub_div]
  have he (x y : ℝ) : (x-y)^2 = x^2 - (2*y*x - y^2) := by ring
  unfold variation moment
  simp_rw [he, hs, avg_mul, avg_const, cond_avg]
  ring

/-- The exact increment in collision probability from sharing the right side. -/
theorem shared_increment (t : ℕ) :
    8 * (sharedCollision t - collision t) = ∑ m ∈ univ.erase zeroMask, variation t m := by
  simp_rw [variation_eq]
  rw [sum_sub_distrib, shared_identity, seven_squares]
  ring

theorem shared_sandwich (t : ℕ) :
    1/8 ≤ collision t ∧ collision t ≤ sharedCollision t := by
  constructor
  · apply sub_nonneg.mp
    rw [excess]
    exact sum_nonneg (fun k _ => sq_nonneg _)
  · have h : 0 ≤ 8 * (sharedCollision t - collision t) := by
      rw [shared_increment]
      apply sum_nonneg
      intro m _
      unfold variation avg
      exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    linarith

theorem shared_upper (t : ℕ) : sharedCollision t ≤ 1 := by
  have h (f : Row t → ℝ) (hf : ∀ a, f a ≤ 1) : avg t f ≤ 1 :=
    (avg_mono (g := fun _ => 1) hf).trans_eq (avg_const _ _)
  exact h _ (fun a => h _ (fun b => h _ (fun c => by split <;> norm_num)))


/-- A sufficient finite-depth inequality, left as an explicit hypothesis.
The start depth need not be zero, and steps of length one can increase. -/
def TwoStep (N : ℕ) (q : ℝ) : Prop :=
  ∀ t ≥ N, sharedCollision (t+2) - 1/8 ≤ q * (sharedCollision t - 1/8)

theorem geometric_bound {N : ℕ} {q : ℝ} (hq : 0 ≤ q) (h : TwoStep N q) (n : ℕ) :
    sharedCollision (n+N) - 1/8 ≤ (7/8:ℝ) * q^(n/2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.zero_div, pow_zero, mul_one, zero_add]
    linarith [shared_upper N]
  | one =>
    rw [show 1/2 = (0:ℕ) by decide, pow_zero, mul_one]
    linarith [shared_upper (1+N)]
  | more n ih _ =>
    rw [show n+2+N = n+N+2 by omega, show (n+2)/2 = n/2+1 by omega, pow_succ]
    refine (h _ (by omega)).trans ((mul_le_mul_of_nonneg_left ih hq).trans ?_)
    exact le_of_eq (by ring)

theorem shared_limit_of_two_step {N : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (h : TwoStep N q) : Tendsto sharedCollision atTop (𝓝 (1/8)) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).comp
    (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have hu : Tendsto (fun n : ℕ => (7/8:ℝ) * q^(n/2)) atTop (𝓝 0) := by
    simpa using hp.const_mul (7/8 : ℝ)
  have hz := squeeze_zero (f := fun n => sharedCollision (n+N) - 1/8)
    (fun n => sub_nonneg.mpr ((shared_sandwich _).1.trans (shared_sandwich _).2))
    (geometric_bound hq h) hu
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa using hz.add (tendsto_const_nhds (x := (1/8:ℝ)))

end LeanGCT.Circuit.PairLaw
