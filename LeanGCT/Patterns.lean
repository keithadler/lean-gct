module
public import LeanGCT.Loops

/-! A rule that erases every row except the repetitions of one pattern.

C is a cyclic word of length N whose words of r letters are all distinct. The rule `keep`
keeps a one when the 2r+1 cells from it on spell a word of C, and writes zero otherwise. -/
@[expose] public section
namespace LeanGCT.Patterns
open Twins Wide Function

/-- All words of r letters in the cyclic word C are distinct. -/
def Distinct {N : ℕ} (r : ℕ) (C : ZMod N → Bool) : Prop :=
  ∀ a b : ZMod N, (∀ t < r, C (a + (t:ℕ)) = C (b + (t:ℕ))) → a = b

/-- Cells i, ..., i+2r of x spell a word of C. -/
def Legal {n N : ℕ} (r : ℕ) (C : ZMod N → Bool) (x : Row n) (i : ZMod n) : Prop :=
  ∃ c, ∀ t < 2*r+1, x (i + (t:ℕ)) = C (c + (t:ℕ))

open Classical in
noncomputable def keep {n N : ℕ} (r : ℕ) (C : ZMod N → Bool) (x : Row n) : Row n :=
  fun i => x i && decide (Legal r C x i)

theorem keep_iff {n N r : ℕ} {C : ZMod N → Bool} {x : Row n} {i : ZMod n} :
    keep r C x i = true ↔ x i = true ∧ Legal r C x i := by simp [keep]

open Classical in
/-- The rule on k cells that reads its window from cell s on. -/
noncomputable def rule {N : ℕ} (k r s : ℕ) (C : ZMod N → Bool) (a : Fin k → Bool) : Bool :=
  decide (∃ h : s + 2*r < k, a ⟨s, by omega⟩ = true ∧
    ∃ c, ∀ t, ∀ ht : t < 2*r+1, a ⟨s+t, by omega⟩ = C (c + (t:ℕ)))

theorem act_rule {n N k r s : ℕ} (C : ZMod N → Bool) (h : s + 2*r < k) (x : Row n) (i : ZMod n) :
    act (rule k r s C) x i = keep r C x (i - 1 + (s:ℕ)) := by
  apply Bool.eq_iff_iff.mpr
  rw [keep_iff]
  simp only [act, rule, decide_eq_true_eq, h, exists_true_left, Legal, Nat.cast_add, add_assoc]

section
variable {N r : ℕ} {C : ZMod N → Bool}

theorem one_ne (hN : 1 < N) (c : ZMod N) : c ≠ c + 1 := by
  have : Fact (1 < N) := ⟨hN⟩
  simp

/-- Within r+1 cells of any place, C has a one. -/
theorem next_one (hN : 1 < N) (d : Distinct r C) (c : ZMod N) :
    ∃ s, 1 ≤ s ∧ s ≤ r+1 ∧ C (c + (s:ℕ)) = true := by
  by_contra no
  push Not at no
  refine one_ne hN (c+1) (d _ _ fun t ht => ?_)
  have a := no (t+1) (by omega) (by omega)
  have b := no (t+2) (by omega) (by omega)
  rw [show c + 1 + (t:ℕ) = c + ((t+1:ℕ):ZMod N) by push_cast; ring,
    show c + 1 + 1 + (t:ℕ) = c + ((t+2:ℕ):ZMod N) by push_cast; ring,
    Bool.eq_false_iff.mpr a, Bool.eq_false_iff.mpr b]

/-- In a fixed row, a one forces everything to its right to follow C. -/
theorem follows (hr : 0 < r) (hN : 1 < N) (d : Distinct r C) {n : ℕ} {x : Row n}
    (fix : keep r C x = x) (T : ℕ) : ∀ (i : ZMod n) (c : ZMod N),
    (∀ t < 2*r+1, x (i + (t:ℕ)) = C (c + (t:ℕ))) → x (i + (T:ℕ)) = C (c + (T:ℕ)) := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro i c h
    by_cases l : T < 2*r+1
    · exact h T l
    obtain ⟨s,s1,s2,hs⟩ := next_one hN d c
    have one : x (i + (s:ℕ)) = true := (h s (by omega)).trans hs
    obtain ⟨c',h'⟩ := (keep_iff.mp ((congrFun fix _).trans one)).2
    have e : c' = c + (s:ℕ) := d _ _ fun t ht => by
      rw [← h' t (by omega), add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add]
      exact h (s+t) (by omega)
    subst e
    have := ih (T-s) (by omega) _ _ h'
    rwa [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)] at this

theorem fixed_zero (hr : 0 < r) (hN : 1 < N) (d : Distinct r C) {n : ℕ} (nd : ¬N ∣ n)
    {x : Row n} (fix : keep r C x = x) : x = fun _ => false := by
  funext i
  by_contra c
  have one : x i = true := by simpa using c
  obtain ⟨c,h⟩ := (keep_iff.mp ((congrFun fix _).trans one)).2
  apply nd
  rw [← ZMod.natCast_eq_zero_iff]
  have : c + (n:ℕ) = c := d _ _ fun t _ => by
    have a := follows hr hN d fix (n+t) i c h
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, follows hr hN d fix t i c h,
      ← add_assoc] at a
    exact a.symm
  simpa using this

theorem keep_le {n : ℕ} (x : Row n) : keep r C x ≤ x := fun i => by
  simp only [keep]; cases x i <;> simp

theorem keep_shift {n : ℕ} (k : ℤ) (x : Row n) :
    keep r C (((shift n)^k) x) = ((shift n)^k) (keep r C x) := by
  funext i
  rw [shift_zpow]
  apply Bool.eq_iff_iff.mpr
  rw [keep_iff, keep_iff]
  simp only [Legal, shift_zpow, add_right_comm]

theorem periodic_fixed {n p : ℕ} (hp : 0 < p) {x : Row n} (h : (keep r C)^[p] x = x) :
    keep r C x = x := by
  have le (m : ℕ) (y : Row n) : (keep r C)^[m] y ≤ y := by
    induction m generalizing y with
    | zero => exact le_rfl
    | succ m ih => exact (ih _).trans (keep_le y)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt hp
  refine le_antisymm (keep_le x) ?_
  rw [show 0+m+1 = m+1 by omega, iterate_succ_apply] at h
  calc x = _ := h.symm
    _ ≤ _ := le m _

/-- Where N does not divide n, the rule and its composite with a shift have isomorphic graphs. -/
theorem same (hr : 0 < r) (hN : 1 < N) (d : Distinct r C) {n : ℕ} (pos : 0 < n) (nd : ¬N ∣ n) :
    Conjugate (keep (n:=n) r C) fun x => ((shift n)^(-1:ℤ)) (keep r C x) := by
  have : NeZero n := ⟨pos.ne'⟩
  refine Drift.conjugate (shift n) _ (-1) (fun x => by simpa using keep_shift (r:=r) (C:=C) 1 x)
    fun x hx m => ?_
  obtain ⟨p,hp,h⟩ := hx
  have fix := periodic_fixed hp h
  have z := fixed_zero hr hN d nd fix
  have fix' : ((shift n)^(-1:ℤ)) (keep r C x) = x := by
    rw [fix, z]; funext i; rw [shift_zpow]
  exact iff_of_true (iterate_fixed fix m) (iterate_fixed fix' m)

/-- At width N they do not. -/
theorem different (hN : 1 < N) (d : Distinct r C) :
    ¬Conjugate (keep (n:=N) r C) fun x => ((shift N)^(-1:ℤ)) (keep r C x) := by
  intro ⟨e,he⟩
  have : NeZero N := ⟨by omega⟩
  have only (x : Row N) (h : ((shift N)^(-1:ℤ)) (keep r C x) = x) : x = fun _ => false := by
    have down (i : ZMod N) : x (i+1) = true → x i = true ∧ Legal r C x i := fun t => by
      have := congrFun h (i+1)
      rw [shift_zpow, t] at this
      exact keep_iff.mp (by simpa using this)
    have all (i : ZMod N) (hi : x i = true) (m : ℕ) : x (i - (m:ℕ)) = true := by
      induction m with
      | zero => simpa using hi
      | succ m ih =>
        refine (down _ ?_).1
        rw [show i - ((m+1:ℕ):ZMod N) + 1 = i - (m:ℕ) by push_cast; ring]; exact ih
    funext i
    by_contra c
    have one : x i = true := by simpa using c
    have every (j : ZMod N) : x j = true := by
      have := all i one (i-j).val
      rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this
    obtain ⟨c,hc⟩ := (down i (every _)).2
    refine one_ne hN c (d _ _ fun t ht => ?_)
    rw [← hc t (by omega), show c + 1 + (t:ℕ) = c + ((t+1:ℕ):ZMod N) by push_cast; ring,
      ← hc (t+1) (by omega), every, every]
  have f0 : keep r C (fun _ : ZMod N => false) = fun _ => false := by funext i; simp [keep]
  have fC : keep r C C = C := by
    funext i
    have : Legal r C C i := ⟨i, fun t _ => rfl⟩
    simp [keep, this]
  have a := only _ ((he C).symm.trans (congrArg e fC))
  have b := only _ ((he fun _ => false).symm.trans (congrArg e f0))
  obtain ⟨s,-,-,hs⟩ := next_one hN d 0
  rw [e.injective (a.trans b.symm)] at hs
  exact Bool.false_ne_true hs
end

/-- A cyclic word of length N with distinct r-letter words forces a multiple of N into every
complete set of widths for the rules on at least 2r+2 cells. -/
theorem forces {N r k : ℕ} {C : ZMod N → Bool} (hr : 0 < r) (hN : 1 < N) (d : Distinct r C)
    (hk : 2*r+2 ≤ k) {A : Set ℕ} (pos : ∀ n ∈ A, 0 < n) (h : Complete k A) : ∃ n ∈ A, N ∣ n := by
  have e1 (n : ℕ) : act (n:=n) (rule k r 1 C) = keep r C := by
    funext x i; rw [act_rule C (by omega)]; simp
  have e0 (n : ℕ) : act (n:=n) (rule k r 0 C) = fun x => ((shift n)^(-1:ℤ)) (keep r C x) := by
    funext x i; rw [act_rule C (by omega), shift_zpow]; simp [sub_eq_add_neg]
  by_contra c
  have := h (rule k r 1 C) (rule k r 0 C) (fun n hn => by
    rw [e1, e0]; exact same hr hN d (pos n hn) fun t => c ⟨n,hn,t⟩) N (by omega)
  rw [e1, e0] at this
  exact different hN d this

end LeanGCT.Patterns
