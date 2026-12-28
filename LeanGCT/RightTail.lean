module
public import LeanGCT.PairLaw
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset Filter Topology
open scoped Classical

/-- Some replacement of the entire suffix starting at R can change this output. -/
def Sensitive (R : ℤ) (n : ℕ) (i : ℤ) (a : ℤ → Bool) : Prop :=
  ∃ b : ℤ → Bool, (∀ j, j < R → a j = b j) ∧ (step30^[n] a) i ≠ (step30^[n] b) i

theorem sensitive_suffix {R i : ℤ} {n : ℕ} {a b : ℤ → Bool}
    (h : ∀ j, i - (n : ℤ) ≤ j → a j = b j) :
    Sensitive R n i a → Sensitive R n i b := by
  rintro ⟨c, hc, hd⟩
  refine ⟨fun j => if j < R then b j else c j, fun j hj => by simp [hj], ?_⟩
  rw [← step30_suffix n a b i h, ← step30_suffix n c (fun j => if j < R then b j else c j) i (by
    intro j hj
    split
    · exact (hc j ‹_›).symm.trans (h j hj)
    · rfl)]
  exact hd

def risk (R : ℤ) (n : ℕ) (i : ℤ) (a : ℤ → Bool) : ℝ :=
  if Sensitive R n i a then 1 else 0

theorem risk_step (R : ℤ) (n : ℕ) (i : ℤ) (a : ℤ → Bool) :
    risk R (n+1) i a ≤ risk R n (i-1) a + risk R n i a +
      (if (step30^[n] a) i then 0 else risk R n (i+1) a) := by
  have h : Sensitive R (n+1) i a → Sensitive R n (i-1) a ∨
      Sensitive R n i a ∨ ((step30^[n] a) i = false ∧ Sensitive R n (i+1) a) := by
    rintro ⟨b, hb, hd⟩
    by_cases l : (step30^[n] a) (i-1) = (step30^[n] b) (i-1)
    · by_cases c : (step30^[n] a) i = (step30^[n] b) i
      · right; right
        simp only [Function.iterate_succ_apply', step30, ← l, ← c] at hd
        cases e : (step30^[n] a) i
        · exact ⟨rfl, b, hb, fun r => hd (by rw [r])⟩
        · simp [e] at hd
      · exact Or.inr (Or.inl ⟨b, hb, c⟩)
    · exact Or.inl ⟨b, hb, l⟩
  unfold risk
  split_ifs <;> norm_num1
  all_goals simp_all

def toggle (t : ℕ) (p : ℤ) (a : Row t) : Row t :=
  fun k => if (k.val : ℤ) = p+t then !(a k) else a k

theorem toggle_inv (t : ℕ) (p : ℤ) : Function.Involutive (toggle t p) := by
  intro a
  funext k
  by_cases h : (k.val : ℤ) = p+t <;> simp [toggle, h]

theorem row_toggle {t : ℕ} {p : ℤ} (hp : -(t : ℤ) ≤ p) (hq : p ≤ t)
    (a : Row t) (j : ℤ) :
    rowAt t (toggle t p a) j = if j = p then !(rowAt t a j) else rowAt t a j := by
  unfold rowAt
  split
  · simp [toggle, Int.toNat_of_nonneg (by omega : 0 ≤ j + t)]
  · simp [show j ≠ p by omega]

def totalRisk (t : ℕ) (R : ℤ) (n : ℕ) (i : ℤ) :=
  ∑ a : Row t, risk R n i (rowAt t a)

/-- The blocker at i has a fresh fair leftmost bit. The risk at i+1
cannot see it, so the right-hand contribution is exactly halved. -/
theorem half_right (t : ℕ) (R : ℤ) (n : ℕ) (i : ℤ)
    (lo : -(t : ℤ) ≤ i-n) (hi : i-n ≤ (t : ℤ)) :
    (∑ a : Row t, if (step30^[n] (rowAt t a)) i then (0 : ℝ)
      else risk R n (i+1) (rowAt t a)) = totalRisk t R n (i+1) / 2 := by
  let e := Function.Involutive.toPerm _ (toggle_inv t (i-n))
  let f := fun a : Row t => if (step30^[n] (rowAt t a)) i then (0 : ℝ)
      else risk R n (i+1) (rowAt t a)
  have h (a : Row t) : f a + f (e a) = risk R n (i+1) (rowAt t a) := by
    have ht (j : ℤ) := row_toggle lo hi a j
    have hs (j : ℤ) (hj : i - (n : ℤ) < j) :
        rowAt t (e a) j = rowAt t a j := (ht j).trans (ite_eq_right (by omega))
    have hb := step30_left_flip n (rowAt t a) (rowAt t (e a)) i
      ((ht _).trans (ite_eq_left rfl)) hs
    have hr : Sensitive R n (i+1) (rowAt t (e a)) ↔ Sensitive R n (i+1) (rowAt t a) :=
      ⟨sensitive_suffix (fun j hj => hs j (by omega)),
       sensitive_suffix (fun j hj => (hs j (by omega)).symm)⟩
    unfold f risk
    rw [hb, hr]
    cases (step30^[n] (rowAt t a)) i <;> simp
  have hh := sum_congr (s₁ := univ) rfl (fun a _ => h a)
  rw [sum_add_distrib, Equiv.sum_comp e f] at hh
  change (∑ a, f a) = _ / 2
  unfold totalRisk
  linarith

theorem totalRisk_bound (t : ℕ) (R : ℤ) (n : ℕ) (i : ℤ)
    (lo : -(t : ℤ) ≤ i-n) (hi : i+n ≤ (t : ℤ)) :
    totalRisk t R n i ≤ Fintype.card (Row t) * (41/64 : ℝ)^n * 8^(i+n-R) := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
    calc
      _ ≤ ∑ _a : Row t, (8 : ℝ)^(i-R) := by
        apply sum_le_sum
        intro a _
        unfold risk
        split
        · rename_i h
          obtain ⟨b, hb, hd⟩ := h
          have hh : R ≤ i := le_of_not_gt (fun h => hd (hb i h))
          exact one_le_zpow₀ (by norm_num) (by omega)
        · exact zpow_nonneg (by norm_num) _
      _ = _ := by simp
  | succ n ih =>
    have h := sum_le_sum (s := univ) (fun a _ => risk_step R n i (rowAt t a))
    rw [sum_add_distrib, sum_add_distrib, half_right t R n i (by omega) (by omega)] at h
    refine h.trans ((add_le_add (add_le_add (ih (i-1) (by omega) (by omega))
      (ih i (by omega) (by omega))) (div_le_div_of_nonneg_right
      (ih (i+1) (by omega) (by omega)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
    rw [show i-1+n-R = i+n-R + (-1 : ℤ) by omega,
        show i+1+n-R = i+n-R + (1 : ℤ) by omega,
        show i+↑(n+1 : ℕ)-R = i+n-R + (1 : ℤ) by omega,
        zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0),
        pow_succ]
    norm_num
    exact le_of_eq (by ring)

def cutoff (t : ℕ) : ℤ := (t : ℤ) + 1 - ↑(t / 5)
def rate : ℝ := 8 * (41 / 64 : ℝ)^5

theorem risk_decay (t : ℕ) :
    totalRisk t (cutoff t) t 0 ≤ Fintype.card (Row t) * rate^(t/5) / 8 := by
  refine (totalRisk_bound t (cutoff t) t 0 (by omega) (by omega)).trans ?_
  have h : (41/64 : ℝ)^t ≤ (41/64 : ℝ)^(5*(t/5)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [show (0:ℤ)+t-cutoff t = ↑(t/5) + (-1:ℤ) by unfold cutoff; omega,
    zpow_add₀ (by norm_num : (8:ℝ) ≠ 0), zpow_natCast, zpow_neg_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg _)) (by positivity : (0:ℝ) ≤ 8^(t/5) * (8:ℝ)⁻¹)).trans ?_
  unfold rate
  rw [pow_mul, mul_pow]
  exact le_of_eq (by ring)

def toggles (t : ℕ) (u v : Bool) : Equiv.Perm (Row t) :=
  ((if u then Function.Involutive.toPerm _ (toggle_inv t 0) else Equiv.refl _)).trans
    (if v then Function.Involutive.toPerm _ (toggle_inv t 1) else Equiv.refl _)

theorem covers (t : ℕ) (ht : 0 < t) (a : Row t) (x y : Bool) :
    ∃ u v, rowAt t (toggles t u v a) =
      fun j => if j = 0 then x else if j = 1 then y else rowAt t a j := by
  refine ⟨rowAt t a 0 ^^ x, rowAt t a 1 ^^ y, ?_⟩
  have h (p : ℤ) (hp : -(t : ℤ) ≤ p) (hq : p ≤ t) (b : Row t) (w : Bool) (j : ℤ) :
      rowAt t ((if w then Function.Involutive.toPerm _ (toggle_inv t p)
        else Equiv.refl _) b) j = if j = p then rowAt t b j ^^ w else rowAt t b j := by
    cases w
    · simp
    · simpa using row_toggle hp hq b j
  funext j
  unfold toggles
  rw [Equiv.trans_apply, h 1 (by omega) (by omega), h 0 (by omega) (by omega)]
  by_cases hj : j = 0
  · simp [hj]
  by_cases hk : j = 1
  · simp [hk]
  simp [hj, hk]

/-- Replace the rightmost floor(t/5) input bits. The replacement can depend
on the full row. The center axes still take precedence. -/
def patch (t : ℕ) (a : Row t) (b : ℤ → Bool) (j : ℤ) :=
  if j < cutoff t then rowAt t a j else b j

def patchedBias (t : ℕ) (m : Pair) (b : Row t → ℤ → Bool) : ℝ :=
  (∑ a : Row t, sign m (code (centerTable t (patch t a (b a))))) / Fintype.card (Row t)

theorem sign_bound (t : ℕ) (ht : 0 < t) (m : Pair) (a : Row t) (b : ℤ → Bool) :
    |sign m (outcome t a) - sign m (code (centerTable t (patch t a b)))| ≤
      2 * ∑ u : Bool, ∑ v : Bool, risk (cutoff t) t 0 (rowAt t (toggles t u v a)) := by
  have hn (u v : Bool) : 0 ≤ risk (cutoff t) t 0 (rowAt t (toggles t u v a)) := by
    unfold risk
    split <;> norm_num
  by_cases he : centerTable t (rowAt t a) = centerTable t (patch t a b)
  · rw [outcome, he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun u _ => sum_nonneg (fun v _ => hn u v)))
  have hd : ∃ x y, centerTable t (rowAt t a) x y ≠ centerTable t (patch t a b) x y := by
    by_contra! h
    exact he (by funext x y; exact h x y)
  obtain ⟨x,y,hxy⟩ := hd
  obtain ⟨u,v,huv⟩ := covers t ht a x y
  have hs : Sensitive (cutoff t) t 0 (rowAt t (toggles t u v a)) := by
    rw [huv]
    refine ⟨fun j => if j = 0 then x else if j = 1 then y else patch t a b j, ?_, hxy⟩
    intro j hj
    simp [patch, hj]
  have hb : 1 ≤ ∑ w : Bool, ∑ z : Bool, risk (cutoff t) t 0 (rowAt t (toggles t w z a)) := by
    let f := fun w z => risk (cutoff t) t 0 (rowAt t (toggles t w z a))
    calc
      (1 : ℝ) = f u v := by simp [f, risk, hs]
      _ ≤ ∑ z, f u z := single_le_sum (f := f u) (fun z _ => hn u z) (mem_univ v)
      _ ≤ ∑ w, ∑ z, f w z := single_le_sum (f := fun w => ∑ z, f w z)
        (fun w _ => sum_nonneg (fun z _ => hn w z)) (mem_univ u)
  refine le_trans (b := (2:ℝ)*1) ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
  unfold sign
  split_ifs <;> norm_num

/-- Absolute values may be taken before averaging over the random row. -/
theorem sign_tail_bound (t : ℕ) (ht : 0 < t) (m : Pair) (b : Row t → ℤ → Bool) :
    (∑ a, |sign m (outcome t a) - sign m (code (centerTable t (patch t a (b a))))|) /
      Fintype.card (Row t) ≤ rate^(t/5) := by
  have he : (∑ a : Row t, 2 * ∑ u : Bool, ∑ v : Bool,
      risk (cutoff t) t 0 (rowAt t (toggles t u v a))) = 8 * totalRisk t (cutoff t) t 0 := by
    rw [← mul_sum, sum_comm]
    have hv (u : Bool) : (∑ a : Row t, ∑ v : Bool,
        risk (cutoff t) t 0 (rowAt t (toggles t u v a))) = 2 * totalRisk t (cutoff t) t 0 := by
      rw [sum_comm]
      have eqv (v : Bool) : (∑ a : Row t, risk (cutoff t) t 0 (rowAt t (toggles t u v a))) =
          totalRisk t (cutoff t) t 0 :=
        Equiv.sum_comp (toggles t u v) (fun a => risk (cutoff t) t 0 (rowAt t a))
      simp_rw [eqv]
      simp
    simp_rw [hv]
    simp
    ring
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun a _ => sign_bound t ht m a (b a))).trans ?_
  rw [he]
  linarith [risk_decay t]

/-- Exponential stability of all seven biases under arbitrary right-tail edits. -/
theorem bias_tail_bound (t : ℕ) (ht : 0 < t) (m : Pair) (b : Row t → ℤ → Bool) :
    |bias t m - patchedBias t m b| ≤ rate^(t/5) := by
  rw [bias_as_average, patchedBias, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Row t)) : (0:ℝ) ≤ _), ← sum_sub_distrib]
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
    (sign_tail_bound t ht m b)

theorem bias_tail_decay (m : Pair) (b : ∀ t, Row t → ℤ → Bool) :
    Tendsto (fun t => bias t m - patchedBias t m (b t)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := rate)
    (by norm_num [rate]) (by norm_num [rate])).comp (Nat.tendsto_div_const_atTop (by decide : 5 ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun t => abs_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact bias_tail_bound t ht m (b t)


/-- It suffices to handle only rows whose last floor(t/5) bits are zero. -/
theorem uniform_iff_trimmed :
    UniformLimit ↔ ∀ m ≠ zeroMask,
      Tendsto (fun t => patchedBias t m (fun _ _ => false)) atTop (𝓝 0) := by
  rw [uniform_iff_bias]
  constructor
  · intro h m hm
    simpa using (h m hm).sub (bias_tail_decay m (fun _ _ _ => false))
  · intro h m hm
    simpa using (bias_tail_decay m (fun _ _ _ => false)).add (h m hm)

end LeanGCT.Circuit.PairLaw
