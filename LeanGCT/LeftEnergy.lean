module
public import LeanGCT.LeftCancellation

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset Filter Topology

/-- Uniform mean over all initial rows. -/
def avg (t : ℕ) (f : Row t → ℝ) : ℝ := (∑ a, f a) / Fintype.card (Row t)

theorem avg_mono {t : ℕ} {f g : Row t → ℝ} (h : ∀ a, f a ≤ g a) :
    avg t f ≤ avg t g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem avg_const (t : ℕ) (c : ℝ) : avg t (fun _ => c) = c := by
  unfold avg
  rw [div_eq_iff (by positivity), sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem avg_mul (t : ℕ) (c : ℝ) (f : Row t → ℝ) :
    avg t (fun a => c * f a) = c * avg t f := by
  rw [avg, ← mul_sum, mul_div_assoc, avg]

theorem avg_sum (t : ℕ) (s : Finset Pair) (f : Pair → Row t → ℝ) :
    avg t (fun a => ∑ m ∈ s, f m a) = ∑ m ∈ s, avg t (f m) := by
  unfold avg
  simp_rw [div_eq_mul_inv]
  rw [sum_comm, ← sum_mul]

theorem avg_sq (t : ℕ) (f : Row t → ℝ) :
    (avg t f)^2 ≤ avg t (fun a => (f a)^2) := by
  have h := avg_mono (t := t) (f := fun a => 2 * avg t f * f a)
    (g := fun a => (f a)^2 + (avg t f)^2)
    (fun a => by nlinarith [sq_nonneg (f a - avg t f)])
  have ha : avg t (fun a => (f a)^2 + (avg t f)^2) =
      avg t (fun a => (f a)^2) + (avg t f)^2 := by
    unfold avg
    rw [sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul,
        mul_comm (Fintype.card (Row t) : ℝ), mul_div_cancel_right₀ _ (by positivity)]
  rw [avg_mul, ha] at h
  linarith

/-- Conditional mean of a parity sign given the right inputs. -/
def cond (t : ℕ) (m : Pair) (a : Row t) :=
  leftMean t (fun c => sign m (outcome t c)) a

def moment (t : ℕ) (m : Pair) := avg t (fun a => (cond t m a)^2)

theorem cond_abs (t : ℕ) (m : Pair) (a : Row t) : |cond t m a| ≤ 1 := by
  unfold cond leftMean
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _),
    div_le_iff₀ (by positivity), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (k : Pair) : |sign m k| = 1 := by unfold sign; split <;> norm_num
  simp [hs]

theorem moment_bounds (t : ℕ) (m : Pair) :
    (leftBound t m)^2 ≤ moment t m ∧ moment t m ≤ leftBound t m := by
  change (avg t (fun a => |cond t m a|))^2 ≤ _ ∧ _ ≤ avg t (fun a => |cond t m a|)
  constructor
  · simpa only [sq_abs, moment] using avg_sq t (fun a => |cond t m a|)
  · apply avg_mono
    intro a
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (cond_abs t m a)

/-- Conditional on the same right half, b and c randomize the left halves
independently. Repeated rows are allowed. -/
def sharedCollision (t : ℕ) :=
  avg t (fun a => avg t (fun b => avg t (fun c =>
    if outcome t (scramble t a b) = outcome t (scramble t a c) then (1:ℝ) else 0)))

theorem conditional_energy (t : ℕ) (a : Row t) :
    ∑ m, (cond t m a)^2 = 8 * avg t (fun b => avg t (fun c =>
      if outcome t (scramble t a b) = outcome t (scramble t a c) then (1:ℝ) else 0)) := by
  let f := fun m b => sign m (outcome t (scramble t a b))
  have h (m : Pair) : (cond t m a)^2 = avg t (fun b => avg t (fun c => f m b * f m c)) := by
    simp_rw [avg_mul]
    change (avg t (f m))^2 = avg t (fun b => f m b * avg t (f m))
    simp_rw [mul_comm _ (avg t (f m)), avg_mul, sq]
  simp_rw [h]
  rw [← avg_sum]
  simp_rw [← avg_sum, f, orthogonal]
  have e (b c : Row t) : (if outcome t (scramble t a b) = outcome t (scramble t a c)
      then (8:ℝ) else 0) = 8 * (if outcome t (scramble t a b) =
      outcome t (scramble t a c) then (1:ℝ) else 0) := by split <;> norm_num
  simp_rw [e, avg_mul]

theorem shared_identity (t : ℕ) :
    ∑ m ∈ univ.erase zeroMask, moment t m = 8 * (sharedCollision t - 1/8) := by
  have hs : ∑ m, moment t m = 8 * sharedCollision t := by
    unfold moment sharedCollision
    rw [← avg_sum]
    simp_rw [conditional_energy, avg_mul]
  have hz : moment t zeroMask = 1 := by
    have h (a : Row t) : cond t zeroMask a = 1 := by
      change avg t (fun b => sign zeroMask (outcome t (scramble t a b))) = 1
      simp [sign, parity, zeroMask, avg_const]
    simp [moment, h, avg_const]
  rw [← add_sum_erase _ _ (mem_univ zeroMask), hz] at hs
  linarith

theorem left_sq_bound (t : ℕ) (m : Pair) (hm : m ≠ zeroMask) :
    (leftBound t m)^2 ≤ 8 * (sharedCollision t - 1/8) := by
  rw [← shared_identity]
  exact (moment_bounds t m).1.trans (single_le_sum (f := moment t)
    (fun k _ => (sq_nonneg _).trans (moment_bounds t k).1) (mem_erase.mpr ⟨hm, mem_univ m⟩))

def LeftDecay : Prop := ∀ m ≠ zeroMask, Tendsto (fun t => leftBound t m) atTop (𝓝 0)

theorem left_decay_iff_shared :
    LeftDecay ↔ Tendsto sharedCollision atTop (𝓝 (1/8)) := by
  constructor
  · intro h
    have hh (m : Pair) (hm : m ≠ zeroMask) : Tendsto (fun t => moment t m) atTop (𝓝 0) :=
      squeeze_zero (fun t => (sq_nonneg _).trans (moment_bounds t m).1)
        (fun t => (moment_bounds t m).2) (h m hm)
    have hs := tendsto_finsetSum (f := fun m t => moment t m)
      (a := fun _ => (0:ℝ)) (univ.erase zeroMask) (fun m hm => hh m (mem_erase.mp hm).1)
    have e (t : ℕ) : (∑ m ∈ univ.erase zeroMask, moment t m) / 8 + 1/8 =
        sharedCollision t := by rw [shared_identity]; ring
    have he := (hs.div_const 8).add (tendsto_const_nhds (x := (1/8 : ℝ)))
    simp only [e] at he
    simpa using he
  · intro h m hm
    have hs : Tendsto (fun t => Real.sqrt (8 * (sharedCollision t - 1/8))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (8 : ℝ))).mul
        (h.sub (tendsto_const_nhds (x := (1/8 : ℝ))))).sqrt
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ => abs_nonneg _) ?_ hs
    intro t
    change |leftBound t m| ≤ _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (left_sq_bound t m hm)


/-- Absolute conditional means are stable under changes small in mean absolute value. -/
theorem left_contraction (t : ℕ) (f g : Row t → ℝ) :
    |avg t (fun a => |leftMean t f a|) - avg t (fun a => |leftMean t g a|)| ≤
      avg t (fun a => |f a - g a|) := by
  have h (a : Row t) :
      abs (|leftMean t f a| - |leftMean t g a|) ≤ leftMean t (fun c => |f c - g c|) a := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    unfold leftMean
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _),
      ← sum_sub_distrib]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  unfold avg
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _),
    ← sum_sub_distrib, ← mean_preserves_sum t (fun a => |f a - g a|)]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a _ => h a))) (Nat.cast_nonneg _)

def editedLeft (t : ℕ) (m : Pair) (b : Row t → ℤ → Bool) :=
  avg t (fun a => |leftMean t (fun c => sign m (code (centerTable t (patch t c (b c))))) a|)

theorem left_tail_bound (t : ℕ) (ht : 0 < t) (m : Pair) (b : Row t → ℤ → Bool) :
    |leftBound t m - editedLeft t m b| ≤ rate^(t/5) :=
  (left_contraction t (fun a => sign m (outcome t a))
    (fun a => sign m (code (centerTable t (patch t a (b a)))))).trans (sign_tail_bound t ht m b)

theorem left_tail_decay (m : Pair) (b : ∀ t, Row t → ℤ → Bool) :
    Tendsto (fun t => leftBound t m - editedLeft t m (b t)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := rate)
    (by norm_num [rate]) (by norm_num [rate])).comp (Nat.tendsto_div_const_atTop (by decide : 5 ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun t => abs_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact left_tail_bound t ht m (b t)

theorem left_decay_iff_edited (b : ∀ t, Row t → ℤ → Bool) :
    LeftDecay ↔ ∀ m ≠ zeroMask, Tendsto (fun t => editedLeft t m (b t)) atTop (𝓝 0) := by
  constructor
  · intro h m hm
    simpa using (h m hm).sub (left_tail_decay m b)
  · intro h m hm
    simpa using (left_tail_decay m b).add (h m hm)

end LeanGCT.Circuit.PairLaw
