module
public import LeanGCT.RightTail

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset

def flipAt (p : ℤ) (a : ℤ → Bool) (j : ℤ) :=
  if j = p then !(a j) else a j

def four (a b c d : Bool) := (a ^^ b) ^^ (c ^^ d)

private theorem update_four (l k j h a b r : Bool) :
    four (l ^^ (a || r)) (k ^^ ((!a) || r))
      (j ^^ (b || (!r))) (h ^^ ((!b) || (!r))) = !(four l k j h) := by
  revert l k j h a b r
  decide

/-- Parity of the depth, written recursively. -/
def oddDepth : ℕ → Bool
  | 0 => false
  | n+1 => !(oddDepth n)

/-- The mixed Boolean derivative in the second and third positions
of the initial cone is independent of the row. -/
theorem mixed_left (n : ℕ) (i p : ℤ) (a : ℤ → Bool) (hp : p = i - n + 1) :
    four (step30^[n] a i) (step30^[n] (flipAt p a) i)
      (step30^[n] (flipAt (p+1) a) i)
      (step30^[n] (flipAt p (flipAt (p+1) a)) i) = oddDepth n := by
  induction n generalizing i with
  | zero =>
    simp [flipAt, show i ≠ p by omega, show i ≠ p+1 by omega, four, oddDepth]
  | succ n ih =>
    have mid (b : ℤ → Bool) : step30^[n] (flipAt p b) i = !(step30^[n] b i) :=
      step30_left_flip n b _ i (by simp [flipAt, show i - (n : ℤ) = p by omega])
        (fun j hj => by simp [flipAt, show j ≠ p by omega])
    have right (b : ℤ → Bool) : step30^[n] (flipAt p b) (i+1) = step30^[n] b (i+1) :=
      step30_suffix n _ b (i+1) (fun j hj => by simp [flipAt, show j ≠ p by omega])
    have far : step30^[n] (flipAt (p+1) a) (i+1) = !(step30^[n] a (i+1)) :=
      step30_left_flip n a _ (i+1) (by simp [flipAt, show i+1 - (n : ℤ) = p+1 by omega])
        (fun j hj => by simp [flipAt, show j ≠ p+1 by omega])
    simp only [Function.iterate_succ_apply', step30, mid, right, far]
    rw [update_four, ih (i-1) (by omega), oddDepth]

def axisRow (a : ℤ → Bool) (x y : Bool) (j : ℤ) :=
  if j = 0 then x else if j = 1 then y else a j

theorem axis_toggle (t : ℕ) (p : ℤ) (lo : -(t : ℤ) ≤ p) (hi : p < 0)
    (a : Row t) (x y : Bool) :
    axisRow (rowAt t (toggle t p a)) x y = flipAt p (axisRow (rowAt t a) x y) := by
  funext j
  by_cases hj : j = p
  · subst j
    simp [axisRow, flipAt, row_toggle lo (by omega : p ≤ (t : ℤ)), show p ≠ 0 by omega,
      show p ≠ 1 by omega]
  · simp [axisRow, flipAt, row_toggle lo (by omega : p ≤ (t : ℤ)), hj]

def leftBit (t : ℕ) : ℤ := 1 - (t : ℤ)

theorem mixed_table (t : ℕ) (ht : 3 ≤ t) (a : Row t) (x y : Bool) :
    let f := fun b => centerTable t (rowAt t b) x y
    let p := leftBit t
    four (f a) (f (toggle t p a)) (f (toggle t (p+1) a))
      (f (toggle t p (toggle t (p+1) a))) = oddDepth t := by
  let p := leftBit t
  have lo : -(t : ℤ) ≤ p := by unfold p leftBit; omega
  have hi : p+1 < 0 := by unfold p leftBit; omega
  let f := fun b => step30^[t] (axisRow (rowAt t b) x y) 0
  change four (f a) (f (toggle t p a)) (f (toggle t (p+1) a))
    (f (toggle t p (toggle t (p+1) a))) = _
  unfold f
  simp only [axis_toggle t p lo (by omega), axis_toggle t (p+1) (by omega) hi]
  exact mixed_left t 0 p _ (by unfold p leftBit; omega)

private theorem four_xor (a b c d e f g h : Bool) :
    four (a ^^ e) (b ^^ f) (c ^^ g) (d ^^ h) = (four a b c d ^^ four e f g h) := by
  revert a b c d e f g h
  decide

private theorem four_and (w a b c d : Bool) :
    four (w && a) (w && b) (w && c) (w && d) = (w && four a b c d) := by
  revert w a b c d
  decide

def phase (t : ℕ) (m : Pair) (a : Row t) := parity m (outcome t a)

/-- Every masked parity is affine in these two bits. -/
theorem phase_four (t : ℕ) (ht : 3 ≤ t) (m : Pair) (a : Row t) :
    let p := leftBit t
    let f := phase t m
    four (f a) (f (toggle t p a)) (f (toggle t (p+1) a))
      (f (toggle t p (toggle t (p+1) a))) = false := by
  simp only [phase, outcome, code, parity, four_xor, four_and, mixed_table t ht a]
  simp

def survives (t : ℕ) (m : Pair) (a : Row t) : Prop :=
  phase t m a = phase t m (toggle t (leftBit t) a) ∧
  phase t m a = phase t m (toggle t (leftBit t + 1) a)

instance (t : ℕ) (m : Pair) (a : Row t) : Decidable (survives t m a) := by
  unfold survives
  infer_instance

private theorem balanced (a b c d : Bool) (h : four a b c d = false) :
    (if a then (-1:ℝ) else 1) + (if b then -1 else 1) +
    (if c then -1 else 1) + (if d then -1 else 1) =
    4 * (if a = b ∧ a = c then (if a then -1 else 1) else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [four] at *

theorem block_sum (t : ℕ) (ht : 3 ≤ t) (m : Pair) (a : Row t) :
    let p := leftBit t
    let f := fun b => sign m (outcome t b)
    f a + f (toggle t p a) + f (toggle t (p+1) a) + f (toggle t p (toggle t (p+1) a)) =
      4 * (if survives t m a then f a else 0) := by
  exact balanced _ _ _ _ (phase_four t ht m a)

theorem sum_toggle (t : ℕ) (p : ℤ) (f : Row t → ℝ) :
    ∑ a, f (toggle t p a) = ∑ a, f a :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (toggle_inv t p)) f

/-- Only blocks constant in both bits contribute to the correlation. -/
theorem bias_cancel (t : ℕ) (ht : 3 ≤ t) (m : Pair) :
    bias t m = (∑ a : Row t, if survives t m a then sign m (outcome t a) else 0) /
      Fintype.card (Row t) := by
  rw [bias_as_average]
  congr 1
  let p := leftBit t
  let f := fun a => sign m (outcome t a)
  let g := fun a => if survives t m a then f a else 0
  have h : (∑ a, (f a + f (toggle t p a) + f (toggle t (p+1) a) +
      f (toggle t p (toggle t (p+1) a)))) = ∑ a, 4 * g a :=
    sum_congr rfl (fun a _ => block_sum t ht m a)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_toggle t (p+1) (fun a => f (toggle t p a)), sum_toggle t p f, sum_toggle t (p+1) f,
    ← mul_sum] at h
  change ∑ a, f a = ∑ a, g a
  linarith

theorem bias_survivor_bound (t : ℕ) (ht : 3 ≤ t) (m : Pair) :
    |bias t m| ≤ ((univ.filter (survives t m)).card : ℝ) / Fintype.card (Row t) := by
  rw [bias_cancel t ht, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _),
    ← sum_filter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (a : Row t) : |sign m (outcome t a)| = 1 := by unfold sign; split <;> norm_num
  simp [h]


/-- Two changes of a three-bit code always have a common nonzero
orthogonal mask. It can depend on the background. -/
theorem some_survivor (t : ℕ) (a : Row t) : ∃ m ≠ zeroMask, survives t m a := by
  have h : ∀ i j k : Pair, ∃ m : Pair, m ≠ zeroMask ∧
      parity m i = parity m j ∧ parity m i = parity m k := by
    decide
  exact h (outcome t a) (outcome t (toggle t (leftBit t) a))
    (outcome t (toggle t (leftBit t+1) a))

def survivorFraction (t : ℕ) (m : Pair) : ℝ :=
  ((univ.filter (survives t m)).card : ℝ) / Fintype.card (Row t)

theorem survivor_floor (t : ℕ) :
    1 ≤ ∑ m ∈ univ.erase zeroMask, survivorFraction t m := by
  have count (m : Pair) : ((univ.filter (survives t m)).card : ℝ) =
      ∑ a, if survives t m a then (1 : ℝ) else 0 := by rw [← sum_filter]; simp
  unfold survivorFraction
  simp_rw [count, div_eq_mul_inv]
  rw [← sum_mul, sum_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  calc
    _ = ∑ _ : Row t, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      obtain ⟨m, hm, ha⟩ := some_survivor t a
      have h := single_le_sum (s := univ.erase zeroMask)
        (f := fun k => if survives t k a then (1 : ℝ) else 0)
        (fun k _ => by split <;> norm_num) (mem_erase.mpr ⟨hm, mem_univ m⟩)
      simpa [ha] using h

theorem survivor_obstruction (t : ℕ) :
    ∃ m ≠ zeroMask, 1/7 ≤ survivorFraction t m := by
  by_contra! h
  have hn : (univ.erase zeroMask).Nonempty :=
    ⟨(true,false,false), mem_erase.mpr ⟨by decide, mem_univ _⟩⟩
  have hl := sum_lt_sum_of_nonempty hn (f := survivorFraction t)
    (g := fun _ => (1/7 : ℝ)) (fun m hm => h m (mem_erase.mp hm).1)
  have hc : (univ.erase zeroMask).card = 7 := by decide
  rw [sum_const, hc] at hl
  have hf := survivor_floor t
  norm_num at hl hf
  linarith


/-- Randomize just the t positions strictly left of the center. -/
def scramble (t : ℕ) (a b : Row t) : Row t :=
  fun k => if k.val < t then a k ^^ b k else a k

def leftMean (t : ℕ) (f : Row t → ℝ) (a : Row t) :=
  (∑ b, f (scramble t a b)) / Fintype.card (Row t)

theorem mean_preserves_sum (t : ℕ) (f : Row t → ℝ) :
    ∑ a, leftMean t f a = ∑ a, f a := by
  have h (b : Row t) : ∑ a, f (scramble t a b) = ∑ a, f a := by
    have hi : Function.Involutive (fun a => scramble t a b) := by
      intro a
      funext k
      by_cases hk : k.val < t <;> simp [scramble, hk]
    exact Equiv.sum_comp (Function.Involutive.toPerm _ hi) f
  unfold leftMean
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card (Row t) : ℝ),
    mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

def leftBound (t : ℕ) (m : Pair) : ℝ :=
  (∑ a, |leftMean t (fun b => sign m (outcome t b)) a|) / Fintype.card (Row t)

theorem bias_le_left (t : ℕ) (m : Pair) : |bias t m| ≤ leftBound t m := by
  rw [bias_as_average, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _),
    ← mean_preserves_sum t (fun a => sign m (outcome t a))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_toggle (t : ℕ) (a : Row t) (p : ℤ) (hp : p < 0) (f : Row t → ℝ) :
    leftMean t (fun b => f (toggle t p b)) a = leftMean t f a := by
  have he (b : Row t) : toggle t p (scramble t a b) = scramble t a (toggle t p b) := by
    funext k
    by_cases h : (k.val : ℤ) = p + t
    · simp [toggle, scramble, h, show k.val < t by omega]
    · simp [toggle, scramble, h]
  unfold leftMean
  simp_rw [he]
  rw [sum_toggle t p (fun b => f (scramble t a b))]

theorem left_le_survivors (t : ℕ) (ht : 3 ≤ t) (m : Pair) :
    leftBound t m ≤ survivorFraction t m := by
  let p := leftBit t
  have hn : p + 1 < 0 := by unfold p leftBit; omega
  let f := fun a => sign m (outcome t a)
  let g := fun a => if survives t m a then f a else 0
  let r := fun a => if survives t m a then (1:ℝ) else 0
  have hc (a : Row t) : leftMean t f a = leftMean t g a := by
    have h : leftMean t (fun b => f b + f (toggle t p b) + f (toggle t (p+1) b) +
        f (toggle t p (toggle t (p+1) b))) a = leftMean t (fun b => 4 * g b) a :=
      congrArg (fun q => leftMean t q a) (funext fun b => block_sum t ht m b)
    have hadd (x y : Row t → ℝ) :
        leftMean t (fun b => x b + y b) a = leftMean t x a + leftMean t y a := by
      simp [leftMean, sum_add_distrib, add_div]
    have hmul : leftMean t (fun b => 4 * g b) a = 4 * leftMean t g a := by
      rw [leftMean, ← mul_sum, mul_div_assoc, leftMean]
    rw [hadd, hadd, hadd, hmul, mean_toggle t a (p+1) hn (fun b => f (toggle t p b)),
      mean_toggle t a p (by omega) f, mean_toggle t a (p+1) hn f] at h
    linarith
  have he (a : Row t) : |g a| = r a := by
    unfold g r f sign
    split_ifs <;> norm_num
  unfold leftBound survivorFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ a, leftMean t r a := by
      apply sum_le_sum
      intro a _
      change |leftMean t f a| ≤ _
      rw [hc, leftMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp [he]
    _ = _ := by rw [mean_preserves_sum]; unfold r; rw [← sum_filter]; simp

open Filter Topology in
theorem uniform_of_left_decay
    (h : ∀ m ≠ zeroMask, Tendsto (fun t => leftBound t m) atTop (𝓝 0)) :
    UniformLimit := by
  apply uniform_iff_bias.mpr
  intro m hm
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) (fun t => bias_le_left t m) (h m hm)

end LeanGCT.Circuit.PairLaw
