module
public import LeanGCT.SharedDecay

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset Filter Topology

/-- Two updates copy the far-left cell with a single conditional flip. -/
def jump (a b c d e : Bool) := a ^^ ((b == c) && (d || e))

theorem jump_truth (a b c d e : Bool) :
    ((a ^^ (b || c)) ^^ ((b ^^ (c || d)) || (c ^^ (d || e)))) =
      jump a b c d e := by
  revert a b c d e
  decide

theorem step_pair (t : ℕ) (a : ℤ → Bool) :
    let z := step30^[t] a
    step30^[t+2] a 0 = jump (z (-2)) (z (-1)) (z 0) (z 1) (z 2) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact jump_truth _ _ _ _ _

/-- Forget two outer sites on each side. -/
def crop (t : ℕ) (a : Row (t+2)) : Row t :=
  fun i => a ⟨i.val + 2, by omega⟩

theorem crop_scramble (t : ℕ) (a b : Row (t+2)) :
    crop t (scramble (t+2) a b) = scramble t (crop t a) (crop t b) := by
  funext i
  simp [crop, scramble]

theorem avg_swap (n k : ℕ) (f : Row n → Row k → ℝ) :
    avg n (fun a => avg k (f a)) = avg k (fun b => avg n (fun a => f a b)) := by
  unfold avg
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul (s := (univ : Finset (Row k))), sum_comm]
  ring

/-- Uniformity of the cropped row by translation invariance. -/
theorem avg_crop (t : ℕ) (f : Row t → ℝ) :
    avg (t+2) (fun a => f (crop t a)) = avg t f := by
  let g := fun (a : Row (t+2)) (b : Row t) => f (fun i => crop t a i ^^ b i)
  have hl (b : Row t) : avg (t+2) (fun a => g a b) = avg (t+2) (fun a => f (crop t a)) := by
    let flip := fun (a : Row (t+2)) (i : Fin (2*(t+2)+1)) =>
      if h : 2 ≤ i.val ∧ i.val < 2*t+3 then a i ^^ b ⟨i.val-2, by omega⟩ else a i
    have hi : Function.Involutive flip := by
      intro a
      funext i
      unfold flip
      split <;> simp
    have he (a : Row (t+2)) : g a b = f (crop t (flip a)) := by
      unfold g
      congr 1
      funext i
      simp [crop, flip, show i.val+2 < 2*t+3 by omega]
    simp_rw [he]
    exact congrArg (fun x : ℝ => x / Fintype.card (Row (t+2)))
      (Equiv.sum_comp (Function.Involutive.toPerm _ hi) (fun a => f (crop t a)))
  have hr (a : Row (t+2)) : avg t (g a) = avg t f := by
    have hi : Function.Involutive (fun b : Row t => fun i => crop t a i ^^ b i) := by
      intro b
      funext i
      simp
    exact congrArg (fun x : ℝ => x / Fintype.card (Row t))
      (Equiv.sum_comp (Function.Involutive.toPerm _ hi) f)
  have h := avg_swap (t+2) t g
  simp_rw [hr, hl, avg_const] at h
  exact h.symm

theorem cone_eq (n : ℕ) (i : ℤ) (a b : ℤ → Bool)
    (h : ∀ j, i-n ≤ j → j ≤ i+n → a j = b j) :
    step30^[n] a i = step30^[n] b i := by
  induction n generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ n ih =>
    simp only [Function.iterate_succ_apply', step30]
    rw [ih (i-1) (fun j hj hk => h j (by omega) (by omega)),
      ih i (fun j hj hk => h j (by omega) (by omega)),
      ih (i+1) (fun j hj hk => h j (by omega) (by omega))]

/-- The five-cell window at the earlier time, for each of the four corners. -/
def window (t : ℕ) (a : Row (t+2)) (x y : Bool) :=
  step30^[t] (axisRow (rowAt (t+2) a) x y)

theorem window_center (t : ℕ) (a : Row (t+2)) :
    code (fun x y => window t a x y 0) = outcome t (crop t a) := by
  unfold outcome
  congr 1
  funext x y
  apply cone_eq
  intro j lo hi
  have h : rowAt (t+2) a j = rowAt t (crop t a) j := by
    unfold rowAt
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    unfold crop
    congr 1
    apply Fin.ext
    simp only
    omega
  simp [axisRow, h]

def before (t : ℕ) (a : Row (t+2)) :=
  code (fun x y => window t a x y 0)

def after (t : ℕ) (a : Row (t+2)) :=
  code (fun x y => let z := window t a x y
                   jump (z (-2)) (z (-1)) (z 0) (z 1) (z 2))

theorem window_after (t : ℕ) (a : Row (t+2)) :
    after t a = outcome (t+2) a := by
  unfold after outcome
  congr 1
  funext x y
  exact (step_pair t (axisRow (rowAt (t+2) a) x y)).symm

/-- Both time slices are sampled on the same enlarged cone. -/
def coupled (n : ℕ) (g : Row n → Row n → ℝ) :=
  avg n (fun a => avg n (fun b => avg n (fun c =>
    g (scramble n a b) (scramble n a c))))

def hit (n : ℕ) (f : Row n → Pair) (a b : Row n) : ℝ :=
  if f a = f b then 1 else 0

theorem coupled_crop (t : ℕ) (g : Row t → Row t → ℝ) :
    coupled (t+2) (fun a b => g (crop t a) (crop t b)) = coupled t g := by
  unfold coupled
  simp_rw [crop_scramble]
  have h (a b : Row t) := avg_crop t (fun c => g (scramble t a b) (scramble t a c))
  have k (a : Row t) := avg_crop t (fun b => avg t (fun c => g (scramble t a b) (scramble t a c)))
  simp_rw [h, k]
  exact avg_crop t (fun a => avg t (fun b => avg t (fun c => g (scramble t a b) (scramble t a c))))

theorem coupled_before (t : ℕ) :
    coupled (t+2) (hit _ (before t)) = sharedCollision t := by
  unfold hit before
  simp_rw [window_center]
  exact coupled_crop t (hit t (outcome t))

theorem coupled_after (t : ℕ) :
    coupled (t+2) (hit _ (after t)) = sharedCollision (t+2) := by
  rw [show after t = outcome (t+2) from funext (window_after t)]
  rfl

def lost (t : ℕ) := coupled (t+2) (fun a b =>
  if before t a = before t b ∧ after t a ≠ after t b then 1 else 0)

def gained (t : ℕ) := coupled (t+2) (fun a b =>
  if before t a ≠ before t b ∧ after t a = after t b then 1 else 0)

theorem coupled_sub (n : ℕ) (f g : Row n → Row n → ℝ) :
    coupled n (fun a b => f a b - g a b) = coupled n f - coupled n g := by
  simp only [coupled, avg, sum_sub_distrib, sub_div]

/-- An exact two-generation evolution equation in terms of the earlier
five-cell windows. No independence between sites in a window is assumed. -/
theorem two_step_balance (t : ℕ) :
    sharedCollision t - sharedCollision (t+2) = lost t - gained t := by
  rw [← coupled_before, ← coupled_after, lost, gained, ← coupled_sub, ← coupled_sub]
  congr 1
  funext a b
  unfold hit
  by_cases h : before t a = before t b <;> by_cases k : after t a = after t b <;>
    simp [h,k]

theorem contraction_iff_balance (N : ℕ) (q : ℝ) :
    TwoStep N q ↔ ∀ t ≥ N, (1-q) * (sharedCollision t - 1/8) ≤ lost t - gained t := by
  unfold TwoStep
  apply forall_congr'
  intro t
  rw [← two_step_balance]
  constructor <;> intro h ht <;> specialize h ht <;> linarith


/-- Enumerate the t fair left bits by binary words, fixing the entire
right side to zero. The center and its right neighbor are the two axes. -/
def zeroSideCode (t w : ℕ) : Pair :=
  code (centerTable t (fun i => if i < 0 then w.testBit ((-i).toNat-1) else false))

/-- Sum over the complete binary word range, counting outputs of one kind. -/
def multiplicity (f : ℕ → Pair) (k : Pair) : ℕ → ℕ
  | 0 => 0
  | n+1 => multiplicity f k n + (if f n = k then 1 else 0)

theorem multiplicity_eq (f : ℕ → Pair) (k : Pair) (n : ℕ) :
    multiplicity f k n = ∑ j ∈ range n, if f j = k then 1 else 0 := by
  induction n with
  | zero => simp [multiplicity]
  | succ n ih => rw [multiplicity, ih, sum_range_succ]

def zeroSideCount (t : ℕ) : ℕ :=
  ∑ k : Pair, (multiplicity (zeroSideCode t) k (2^t))^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem zero_side_values : zeroSideCount 3 = 16 ∧ zeroSideCount 5 = 336 := by
  decide +kernel

theorem zero_side_increases :
    (zeroSideCount 3 : ℝ) / (2^3)^2 < (zeroSideCount 5 : ℝ) / (2^5)^2 := by
  rw [zero_side_values.1, zero_side_values.2]
  norm_num


/-- One or two sites beyond the earlier right boundary. A path starting
at the second-to-last input has room to miss at most one leftward move. -/
def edgeWeight (n : ℕ) (d : ℤ) : ℝ :=
  if d < 0 then 0 else if d = 0 then (1/2:ℝ)^n else (2*n+1:ℝ) * (1/2:ℝ)^n

theorem edge_rec (n : ℕ) (d : ℤ) (hd : d ≤ 1) :
    edgeWeight n (d-2) + edgeWeight n (d-1) + edgeWeight n d / 2 =
    edgeWeight (n+1) d := by
  rcases lt_trichotomy d 0 with h|h|h
  · simp [edgeWeight, h, show d-2 < 0 by omega, show d-1 < 0 by omega]
  · subst d
    norm_num [edgeWeight, pow_succ]
    ring
  · have : d = 1 := by omega
    subst d
    norm_num [edgeWeight, pow_succ]
    ring

theorem narrow_risk (t : ℕ) (R : ℤ) (n : ℕ) (i : ℤ)
    (lo : -(t : ℤ) ≤ i-n) (hi : i+n ≤ (t : ℤ)) (hd : i+n-R ≤ 1) :
    totalRisk t R n i ≤ Fintype.card (Row t) * edgeWeight n (i+n-R) := by
  induction n generalizing i with
  | zero =>
    calc
      _ ≤ ∑ _a : Row t, edgeWeight 0 (i+↑(0:ℕ)-R) := by
        apply sum_le_sum
        intro a _
        by_cases h : i < R
        · have hn : ¬Sensitive R 0 i (rowAt t a) := by
            rintro ⟨b, hb, hh⟩
            exact hh (hb i h)
          simp [risk, hn, edgeWeight, show i-R < 0 by omega]
        · simp [edgeWeight, show ¬i-R < 0 by omega, risk]
          split <;> norm_num
      _ = _ := by simp
  | succ n ih =>
    have h := sum_le_sum (s := univ) (fun a _ => risk_step R n i (rowAt t a))
    rw [sum_add_distrib, sum_add_distrib, half_right t R n i (by omega) (by omega)] at h
    refine h.trans ((add_le_add (add_le_add (ih (i-1) (by omega) (by omega) (by omega))
      (ih i (by omega) (by omega) (by omega))) (div_le_div_of_nonneg_right
      (ih (i+1) (by omega) (by omega) (by omega)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
    rw [← edge_rec n _ hd,
        show i-1+n-R = i+↑(n+1:ℕ)-R-2 by omega,
        show i+n-R = i+↑(n+1:ℕ)-R-1 by omega,
        show i+1+n-R = i+↑(n+1:ℕ)-R by omega]
    exact le_of_eq (by ring)

def penalty (n : ℕ) (a : Row n) : ℝ :=
  ∑ u : Bool, ∑ v : Bool, risk ((n:ℤ)-1) n 0 (rowAt n (toggles n u v a))

theorem penalty_nonneg (n : ℕ) (a : Row n) : 0 ≤ penalty n a := by
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  unfold risk
  split <;> norm_num

theorem penalty_mean (n : ℕ) :
    avg n (penalty n) ≤ 4 * ((2*n+1:ℝ) * (1/2:ℝ)^n) := by
  let R := (n:ℤ)-1
  have hv (u : Bool) : (∑ a : Row n, ∑ v : Bool,
      risk R n 0 (rowAt n (toggles n u v a))) = 2 * totalRisk n R n 0 := by
    rw [sum_comm]
    have he (v : Bool) : (∑ a : Row n, risk R n 0 (rowAt n (toggles n u v a))) =
        totalRisk n R n 0 :=
      Equiv.sum_comp (toggles n u v) (fun a => risk R n 0 (rowAt n a))
    simp_rw [he]
    simp
  have he : ∑ a : Row n, penalty n a = 4 * totalRisk n R n 0 := by
    unfold R at hv
    unfold penalty
    rw [sum_comm]
    simp_rw [hv]
    simp
    ring
  rw [avg, he, div_le_iff₀ (by positivity)]
  have h := narrow_risk n R n 0 (by omega) (by omega) (by unfold R; omega)
  rw [show (0:ℤ)+n-R = 1 by unfold R; omega] at h
  rw [show edgeWeight n 1 = (2*n+1:ℝ) * (1/2:ℝ)^n by norm_num [edgeWeight]] at h
  linarith

/-- A replacement can see the whole input, but must preserve the old right edge
and everything to its left. -/
def replaceTwo (n : ℕ) (b : Row n → ℤ → Bool) (a : Row n) :=
  fun j => if j < (n:ℤ)-1 then rowAt n a j else b a j

def edited (n : ℕ) (b : Row n → ℤ → Bool) (a : Row n) :=
  code (centerTable n (replaceTwo n b a))

theorem penalty_change (n : ℕ) (hn : 0 < n) (b : Row n → ℤ → Bool) (a : Row n)
    (h : outcome n a ≠ edited n b a) : 1 ≤ penalty n a := by
  have hd : ∃ x y, centerTable n (rowAt n a) x y ≠ centerTable n (replaceTwo n b a) x y := by
    by_contra! he
    exact h (congrArg code (by funext x y; exact he x y))
  obtain ⟨x,y,hxy⟩ := hd
  obtain ⟨u,v,huv⟩ := covers n hn a x y
  have hs : Sensitive ((n:ℤ)-1) n 0 (rowAt n (toggles n u v a)) := by
    rw [huv]
    refine ⟨fun j => if j = 0 then x else if j = 1 then y else replaceTwo n b a j, ?_, hxy⟩
    intro j hj
    simp [replaceTwo, hj]
  let f := fun w z => risk ((n:ℤ)-1) n 0 (rowAt n (toggles n w z a))
  have hf (w z) : 0 ≤ f w z := by unfold f risk; split <;> norm_num
  calc
    (1 : ℝ) = f u v := by simp [f, risk, hs]
    _ ≤ ∑ z, f u z := single_le_sum (f := f u) (fun z _ => hf u z) (mem_univ v)
    _ ≤ ∑ w, ∑ z, f w z := single_le_sum (f := fun w => ∑ z, f w z)
      (fun w _ => sum_nonneg (fun z _ => hf w z)) (mem_univ u)

theorem avg_abs_le (n : ℕ) (f g : Row n → ℝ) (h : ∀ a, |f a| ≤ g a) :
    |avg n f| ≤ avg n g := by
  rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row n)) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a _ => h a))) (Nat.cast_nonneg _)

theorem avg_add (n : ℕ) (f g : Row n → ℝ) :
    avg n (fun a => f a + g a) = avg n f + avg n g := by
  simp only [avg, sum_add_distrib, add_div]

theorem marginal_left (n : ℕ) (f : Row n → ℝ) :
    avg n (fun a => avg n (fun b => f (scramble n a b))) = avg n f := by
  change avg n (leftMean n f) = _
  rw [avg, mean_preserves_sum, avg]

theorem collision_edit_bound (n : ℕ) (hn : 0 < n) (b : Row n → ℤ → Bool) :
    |sharedCollision n - coupled n (hit n (edited n b))| ≤ 8 * (2*n+1:ℝ) * (1/2:ℝ)^n := by
  have h (a c : Row n) :
      |hit n (outcome n) a c - hit n (edited n b) a c| ≤ penalty n a + penalty n c := by
    have hx := penalty_nonneg n a
    have hy := penalty_nonneg n c
    by_cases ha : outcome n a = edited n b a
    · by_cases hc : outcome n c = edited n b c
      · simp [hit, ha, hc, add_nonneg hx hy]
      have hh := penalty_change n hn b c hc
      unfold hit
      split_ifs <;> norm_num <;> linarith
    have hh := penalty_change n hn b a ha
    unfold hit
    split_ifs <;> norm_num <;> linarith
  change |coupled n (hit n (outcome n)) - _| ≤ _
  rw [← coupled_sub]
  refine le_trans (b := coupled n (fun a c => penalty n a + penalty n c)) ?_ ?_
  · apply avg_abs_le
    intro a
    apply avg_abs_le
    intro c
    exact avg_abs_le _ _ _ (fun d => h _ _)
  · unfold coupled
    simp_rw [avg_add, avg_const, marginal_left]
    linarith [penalty_mean n]

/-- A sufficient condition only involving the extended left side and the old
right side. The explicit margin pays for both new right inputs. -/
def fixedEdge (t : ℕ) :=
  coupled (t+2) (hit (t+2) (edited (t+2) (fun _ _ => false)))

def edgeError (t : ℕ) : ℝ := 8 * (2*↑(t+2:ℕ)+1:ℝ) * (1/2:ℝ)^(t+2)

theorem boundary_interval (t : ℕ) :
    |sharedCollision (t+2) - fixedEdge t| ≤ edgeError t :=
  collision_edit_bound (t+2) (by omega) (fun _ _ => false)

theorem two_step_of_fixed_edge (N : ℕ) (q : ℝ)
    (h : ∀ t ≥ N, fixedEdge t - 1/8 + edgeError t ≤ q * (sharedCollision t - 1/8)) :
    TwoStep N q := by
  intro t ht
  have hu := (abs_le.mp (boundary_interval t)).2
  linarith [h t ht]


theorem edge_half (t : ℕ) : edgeError (t+2) ≤ edgeError t / 2 := by
  unfold edgeError
  rw [pow_add (1/2:ℝ) (t+2) 2]
  push_cast
  have h : 0 ≤ (1/2:ℝ)^(t+2) := by positivity
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) h]

def adjustedGap (t : ℕ) := sharedCollision t - 1/8 + 4 * edgeError t

/-- Absorb the two newly exposed right inputs into a decaying allowance. -/
theorem adjusted_step (t : ℕ) (q : ℝ) (hq : 3/4 ≤ q)
    (h : fixedEdge t - 1/8 ≤ q * (sharedCollision t - 1/8)) :
    adjustedGap (t+2) ≤ q * adjustedGap t := by
  have hp : 0 ≤ edgeError t := by unfold edgeError; positivity
  have hu := (abs_le.mp (boundary_interval t)).2
  unfold adjustedGap
  linarith [edge_half t, mul_le_mul_of_nonneg_right hq hp]

/-- No extra margin is needed for convergence if the fixed-edge inequality
can be proved eventually. That inequality is a hypothesis. -/
theorem shared_limit_of_fixed_edge (N : ℕ) (q : ℝ) (hq : q < 1)
    (h : ∀ t ≥ N, fixedEdge t - 1/8 ≤ q * (sharedCollision t - 1/8)) :
    Tendsto sharedCollision atTop (𝓝 (1/8)) := by
  let r := max q (3/4:ℝ)
  have hr : 3/4 ≤ r := le_max_right _ _
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := max_lt hq (by norm_num)
  have hd (t : ℕ) : 0 ≤ sharedCollision t - 1/8 :=
    sub_nonneg.mpr ((shared_sandwich t).1.trans (shared_sandwich t).2)
  have step (t : ℕ) (ht : N ≤ t) : adjustedGap (t+2) ≤ r * adjustedGap t :=
    adjusted_step t r hr ((h t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd t)))
  let K := max (adjustedGap N) (adjustedGap (1+N))
  have hg (n : ℕ) : adjustedGap (n+N) ≤ K * r^(n/2) := by
    induction n using Nat.twoStepInduction with
    | zero => rw [zero_add, Nat.zero_div, pow_zero, mul_one]; exact le_max_left _ _
    | one => rw [show 1/2 = (0:ℕ) by decide, pow_zero, mul_one]; exact le_max_right _ _
    | more n ih _ =>
      rw [show n+2+N = n+N+2 by omega, show (n+2)/2 = n/2+1 by omega, pow_succ]
      refine (step _ (by omega)).trans ((mul_le_mul_of_nonneg_left ih hr0).trans ?_)
      exact le_of_eq (by ring)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
    (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have hu : Tendsto (fun n : ℕ => K * r^(n/2)) atTop (𝓝 0) := by
    simpa using hp.const_mul K
  have hz : Tendsto (fun n => sharedCollision (n+N) - 1/8) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => hd _) _ hu
    intro n
    refine le_trans ?_ (hg n)
    unfold adjustedGap
    exact le_add_of_nonneg_right (by unfold edgeError; positivity)
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa using hz.add (tendsto_const_nhds (x := (1/8:ℝ)))

end LeanGCT.Circuit.PairLaw
