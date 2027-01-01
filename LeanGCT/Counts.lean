module
public import LeanGCT.Walk
public import LeanGCT.SmallRings

/-! Invariant counts of elementary rules, as traces of transfer matrices. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins Finset Walk

/-- `agree j k` counts rows with equal j-th and k-th iterates. `coll q k` counts
lists of q+1 rows with one common k-th iterate. -/
inductive Kind
  | agree (j k : ℕ)
  | coll (q k : ℕ)

namespace Kind
def extra : Kind → ℕ
  | agree _ _ => 0
  | coll q _ => q
abbrev rows (c : Kind) : ℕ := c.extra + 1
def len : Kind → ℕ
  | agree j k => 2 * max j k
  | coll _ k => 2*k

def Holds {X : Type} (F : X → X) : (c : Kind) → (Fin c.rows → X) → Prop
  | agree j k, x => F^[j] (x 0) = F^[k] (x 0)
  | coll _ k, x => ∀ t, F^[k] (x t) = F^[k] (x 0)
end Kind

open Classical in
noncomputable def count (c : Kind) (n : ℕ) [NeZero n] (r : ℕ) : ℕ :=
  (univ.filter fun x : Fin c.rows → Row n => c.Holds (wolfram r) x).card

theorem count_eq (c : Kind) (n : ℕ) [NeZero n] {r s : ℕ}
    (h : Conjugate (wolfram (n:=n) r) (wolfram s)) : count c n r = count c n s := by
  classical
  obtain ⟨e,he⟩ := h
  have it (k : ℕ) (x : Row n) : e ((wolfram r)^[k] x) = (wolfram s)^[k] (e x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, he]
  unfold count
  apply Finset.card_bij (fun x _ t => e (x t))
  · intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    cases c with
    | agree j k => exact (it j _).symm.trans ((congrArg e hx.2).trans (it k _))
    | coll q k => exact fun t => (it k _).symm.trans ((congrArg e (hx.2 t)).trans (it k _))
  · intro x _ y _ h
    funext t
    exact e.injective (congrFun h t)
  · intro y hy
    refine ⟨fun t => e.symm (y t), ?_, by funext t; simp⟩
    rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    cases c with
    | agree j k =>
      apply e.injective
      rw [it, it, e.apply_symm_apply]
      exact hy.2
    | coll q k =>
      intro t
      apply e.injective
      rw [it, it, e.apply_symm_apply, e.apply_symm_apply]
      exact hy.2 t

/-- One update of cells read from right to left. -/
def back (r : ℕ) (u : ℕ → Bool) : ℕ → Bool := fun i => gate r (u (i+2)) (u (i+1)) (u i)

theorem back_near (r k : ℕ) {u v : ℕ → Bool} {m : ℕ} (h : ∀ i ≤ m + 2*k, u i = v i) :
    ∀ i ≤ m, (back r)^[k] u i = (back r)^[k] v i := by
  induction k generalizing u v with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    intro i hi
    unfold back
    rw [h i (by omega), h (i+1) (by omega), h (i+2) (by omega)]

theorem back_ring {n : ℕ} (r k : ℕ) (x : Row n) (i : ZMod n) :
    (back r)^[k] (fun j : ℕ => x (i-j)) = fun j : ℕ => (wolfram r)^[k] x (i-k-j) := by
  induction k generalizing x i with
  | zero => funext j; simp
  | succ k ih =>
    have e : back r (fun j : ℕ => x (i-j)) = fun j : ℕ => wolfram r x (i-1-j) := by
      funext j
      simp only [back, gate, wolfram]
      rw [show i - ((j+2:ℕ) : ZMod n) = i-1-j-1 by push_cast; ring,
        show i - ((j+1:ℕ) : ZMod n) = i-1-j by push_cast; ring,
        show i - (j : ZMod n) = i-1-j+1 by ring]
    rw [Function.iterate_succ_apply, e, ih, Function.iterate_succ_apply]
    funext j
    exact congrArg _ (show i - 1 - (k : ZMod n) - j = i - ((k+1:ℕ) : ZMod n) - j by
      push_cast; ring)

/-- Row t of a window whose letters are written in base 2^q. -/
def line (q w t : ℕ) : ℕ → Bool := fun k => (w / (2^q)^k % 2^q).testBit t

/-- The local test of a count. -/
def Kind.test (r : ℕ) : Kind → ℕ → Bool
  | .agree j k, w => (back r)^[j] (line 1 w 0) (max j k - j) == (back r)^[k] (line 1 w 0) (max j k - k)
  | .coll q k, w => (List.range (q+1)).all fun t =>
      (back r)^[k] (line (q+1) w t) 0 == (back r)^[k] (line (q+1) w 0) 0

theorem window_digit {A n : ℕ} (m : ℕ) (y : ZMod n → Fin A) (i : ZMod n) {k : ℕ} (hk : k < m) :
    window m y i / A^k % A = (y (i-k)).val := by
  induction k generalizing m i with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ p, m = p+1 := ⟨m-1, by omega⟩
    rw [window_succ]
    simp [Nat.mod_eq_of_lt (y i).isLt]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ p, m = p+1 := ⟨m-1, by omega⟩
    have hA : 0 < A := lt_of_le_of_lt (Nat.zero_le _) (y i).isLt
    rw [window_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hA,
      Nat.div_eq_of_lt (y i).isLt, Nat.add_zero, ih _ _ (by omega)]
    congr 2
    push_cast
    ring

/-- Lists of q bits as letters. -/
noncomputable def pack (q : ℕ) : (Fin q → Bool) ≃ Fin (2^q) :=
  (Equiv.ofBijective (fun (a : Fin (2^q)) (t : Fin q) => a.val.testBit t.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_), by simp⟩
    by_cases hi : i < q
    · exact congrFun h ⟨i,hi⟩
    · have le : 2^q ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt le),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt le)])).symm

theorem pack_bit {q : ℕ} (b : Fin q → Bool) (t : Fin q) : (pack q b).val.testBit t.val = b t :=
  congrFun ((pack q).symm_apply_apply b) t

def letters {q n : ℕ} (x : Fin q → Row n) (i : ZMod n) : Fin q → Bool := fun t => x t i

theorem line_window {q n m : ℕ} (x : Fin q → Row n) (i : ZMod n) (t : Fin q) {k : ℕ} (hk : k < m) :
    line q (window m (fun i => pack q (letters x i)) i) t.val k = x t (i-k) := by
  unfold line
  rw [window_digit m _ i hk, pack_bit]
  rfl

theorem back_window {q n m : ℕ} (r k : ℕ) (x : Fin q → Row n) (i : ZMod n) (t : Fin q)
    {j : ℕ} (hj : j + 2*k < m) :
    (back r)^[k] (line q (window m (fun i => pack q (letters x i)) i) t.val) j =
      (wolfram r)^[k] (x t) (i-k-j) := by
  rw [back_near r k (v := fun j : ℕ => x t (i-j)) (fun p hp => line_window x i t (by omega)) j le_rfl,
    back_ring]

theorem test_ring {n : ℕ} (c : Kind) (r : ℕ) (x : Fin c.rows → Row n) :
    (∀ i, c.test r (window (c.len+1) (fun i => pack c.rows (letters x i)) i) = true) ↔
      c.Holds (wolfram r) x := by
  cases c with
  | agree j k =>
    have e (i : ZMod n) : Kind.test r (.agree j k) (window ((Kind.agree j k).len+1)
        (fun i => pack (Kind.agree j k).rows (letters x i)) i) = true ↔
        (wolfram r)^[j] (x 0) (i - (max j k : ℕ)) = (wolfram r)^[k] (x 0) (i - (max j k : ℕ)) := by
      have a := back_window (q:=1) (m:=2*max j k+1) r j x i 0 (j := max j k - j) (by omega)
      have b := back_window (q:=1) (m:=2*max j k+1) r k x i 0 (j := max j k - k) (by omega)
      rw [show i - (j : ZMod n) - ((max j k - j : ℕ) : ZMod n) = i - (max j k : ℕ) by
        rw [Nat.cast_sub (le_max_left _ _)]; ring] at a
      rw [show i - (k : ZMod n) - ((max j k - k : ℕ) : ZMod n) = i - (max j k : ℕ) by
        rw [Nat.cast_sub (le_max_right _ _)]; ring] at b
      exact ⟨fun h => a.symm.trans ((eq_of_beq h).trans b),
        fun h => beq_iff_eq.mpr (a.trans (h.trans b.symm))⟩
    constructor
    · intro h
      funext i
      have := (e (i + (max j k : ℕ))).mp (h _)
      simpa using this
    · intro h i
      exact (e i).mpr (congrFun h _)
  | coll q k =>
    have e (i : ZMod n) : Kind.test r (.coll q k) (window ((Kind.coll q k).len+1)
        (fun i => pack (Kind.coll q k).rows (letters x i)) i) = true ↔
        ∀ t, (wolfram r)^[k] (x t) (i-k) = (wolfram r)^[k] (x 0) (i-k) := by
      have a (t : Fin (q+1)) := back_window (q:=q+1) (m:=2*k+1) r k x i t (j := 0) (by omega)
      simp only [Nat.cast_zero, sub_zero] at a
      have a0 := a 0
      simp only [Kind.test, List.all_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · intro h t
        exact (a t).symm.trans ((h t.val t.isLt).trans a0)
      · intro h t ht
        exact (a ⟨t,ht⟩).trans ((h ⟨t,ht⟩).trans a0.symm)
    constructor
    · intro h t
      funext i
      have := (e (i + k)).mp (h _) t
      simpa using this
    · intro h i
      exact (e i).mpr fun t => congrFun (h t) _

/-- The transfer matrix of a count, acting on columns. -/
abbrev Kind.size (c : Kind) := (2^c.rows)^c.len
abbrev Kind.tr (c : Kind) (r n : ℕ) := trace (2^c.rows) c.size (c.test r) n

theorem count_trace (c : Kind) (r n : ℕ) [NeZero n] : count c n r = c.tr r n := by
  classical
  rw [Kind.tr, trace_count (Nat.pow_pos (by decide)) (c.test r) n, count]
  apply Finset.card_bij (fun x _ i => pack c.rows (letters x i))
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, (test_ring c r x).mpr hx.2⟩
  · intro x _ y _ h
    funext t i
    exact congrFun ((pack c.rows).injective (congrFun h i)) t
  · intro y hy
    refine ⟨fun t i => (pack c.rows).symm (y i) t, ?_, ?_⟩
    · rw [mem_filter] at hy ⊢
      refine ⟨mem_univ _, (test_ring c r _).mp ?_⟩
      have : (fun i => pack c.rows (letters (fun t i => (pack c.rows).symm (y i) t) i)) = y := by
        funext i
        exact (pack c.rows).apply_symm_apply (y i)
      rw [this]
      exact hy.2
    · funext i
      exact (pack c.rows).apply_symm_apply (y i)

/-- Different traces at a positive width forbid a conjugacy there. -/
theorem trace_separates (c : Kind) {r s n : ℕ} (hn : 0 < n) (h : c.tr r n ≠ c.tr s n) :
    ¬Small.iso n r s := by
  have : NeZero n := ⟨hn.ne'⟩
  intro q
  apply h
  rw [← count_trace, ← count_trace]
  exact count_eq c n q

end LeanGCT.Classification
