module
public import LeanGCT.Machine
public import LeanGCT.Drift
public import LeanGCT.Wide

/-! Rule 7739 on four cells, run on very many rows at once. Bit i*B+w of a number holds
cell i of row w, for B = 2^m rows. One step of the rule is then a few shifts and bitwise
operations on large numbers, which Lean's kernel does natively. -/
@[expose] public section
namespace LeanGCT.Wide
open Twins Walk

/-- A rule on four cells by its number, first cell most significant. -/
def rule4 (r : ℕ) (a : Fin 4 → Bool) : Bool :=
  r.testBit (8 * (a 0).toNat + 4 * (a 1).toNat + 2 * (a 2).toNat + (a 3).toNat)

abbrev F {n : ℕ} : Row n → Row n := act (rule4 7739)

theorem F_apply {n : ℕ} (x : Row n) (i : ZMod n) : F x i =
    ((xor (x i) (x (i+1) || x (i+2)) && x (i-1)) ||
      (xor (x (i-1)) true && (xor (x (i+1)) true || (xor (x i) true && x (i+2))))) := by
  have e1 : i - 1 + ((1 : Fin 4).val : ZMod n) = i := by simp
  have e2 : i - 1 + ((2 : Fin 4).val : ZMod n) = i+1 := by
    change i - 1 + ((2:ℕ):ZMod n) = _; push_cast; ring
  have e3 : i - 1 + ((3 : Fin 4).val : ZMod n) = i+2 := by
    change i - 1 + ((3:ℕ):ZMod n) = _; push_cast; ring
  have e0 : i - 1 + ((0 : Fin 4).val : ZMod n) = i-1 := by simp
  simp only [act, rule4, e0, e1, e2, e3]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> cases x (i+2) <;> rfl

/-- The rows encoded by a number. -/
structure Sem (n B V : ℕ) (X : ℕ → Row n) : Prop where
  lt : V < 2^(n*B)
  bit : ∀ w < B, ∀ i < n, V.testBit (i*B+w) = X w (i : ZMod n)

theorem index_lt {n B i w : ℕ} (hi : i < n) (hw : w < B) : i*B+w < n*B := by
  have : (i+1)*B ≤ n*B := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul] at this; omega

noncomputable def dbl (n B V : ℕ) : ℕ := Nat.add (Nat.mul (Nat.pow 2 (Nat.mul n B)) V) V

theorem rot_bit {n B V : ℕ} {X : ℕ → Row n} (s : Sem n B V X) {e w i : ℕ} (he : e < n)
    (hw : w < B) (hi : i < n) :
    (dbl n B V >>> (e*B)).testBit (i*B+w) = X w ((i:ZMod n) + (e:ZMod n)) := by
  change ((2^(n*B) * V + V) >>> (e*B)).testBit (i*B+w) = _
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add V s.lt]
  by_cases c : i+e < n
  · rw [show e*B + (i*B+w) = (i+e)*B+w by ring, ite_eq_left (index_lt c hw), s.bit w hw _ c]
    push_cast; rfl
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
    have : e*B + (i*B+w) = n*B + (r*B+w) := by
      calc _ = (i+e)*B+w := by ring
        _ = _ := by rw [hr]; ring
    rw [this, ite_eq_right (by omega), Nat.add_sub_cancel_left, s.bit w hw r (by omega)]
    congr 1
    have q := congrArg (Nat.cast : ℕ → ZMod n) hr
    push_cast at q
    rw [q]; simp

theorem and_full {M p x : ℕ} (h : p < M) : (x &&& (2^M-1)).testBit p = x.testBit p := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true h, Bool.and_true]

theorem and_full_lt (M x : ℕ) : x &&& (2^M-1) < 2^M := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Shift every row by e cells. -/
noncomputable def turn (n B E e V : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (dbl n B V) (Nat.mul e B)) E

/-- Row x read from cell e on. -/
def from_ {n : ℕ} (e : ℕ) (x : Row n) : Row n := fun i => x (i + (e : ZMod n))

theorem turn_sem {n B V : ℕ} {X : ℕ → Row n} (s : Sem n B V X) {e : ℕ} (he : e < n) :
    Sem n B (turn n B (2^(n*B)-1) e V) fun w => from_ e (X w) := by
  refine ⟨and_full_lt _ _, fun w hw i hi => ?_⟩
  change ((dbl n B V >>> (e*B)) &&& (2^(n*B)-1)).testBit _ = _
  rw [and_full (index_lt hi hw), rot_bit s he hw hi]; rfl

noncomputable def rule (E a b c d : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.land (Nat.xor b (Nat.lor c d)) a)
    (Nat.land (Nat.xor a E) (Nat.lor (Nat.xor c E) (Nat.land (Nat.xor b E) d)))) E

/-- One step of Rule 7739 on all rows. -/
noncomputable def step (n B E V : ℕ) : ℕ :=
  forceN (dbl n B V) fun W =>
  forceN (Nat.shiftRight W (Nat.mul (Nat.sub n 1) B)) fun a =>
  forceN (Nat.shiftRight W (Nat.mul (Nat.mod 1 n) B)) fun c =>
  forceN (Nat.shiftRight W (Nat.mul (Nat.mod 2 n) B)) fun d => rule E a V c d

theorem step_sem {n B V : ℕ} {X : ℕ → Row n} (hn : 0 < n) (s : Sem n B V X) :
    Sem n B (step n B (2^(n*B)-1) V) fun w => F (X w) := by
  simp only [step, forceN_eq]
  refine ⟨and_full_lt _ _, fun w hw i hi => ?_⟩
  have p := index_lt (B := B) hi hw
  have q : (2^(n*B)-1).testBit (i*B+w) = true := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true p]
  have a : (Nat.shiftRight (dbl n B V) (Nat.mul (Nat.sub n 1) B)).testBit (i*B+w) = X w (i-1) := by
    refine (rot_bit s (Nat.sub_lt hn (by decide)) hw hi).trans ?_
    rw [Nat.cast_sub hn]; simp [sub_eq_add_neg]
  have c : (Nat.shiftRight (dbl n B V) (Nat.mul (Nat.mod 1 n) B)).testBit (i*B+w) = X w (i+1) := by
    refine (rot_bit s (Nat.mod_lt 1 hn) hw hi).trans ?_
    rw [ZMod.natCast_mod]; simp
  have d : (Nat.shiftRight (dbl n B V) (Nat.mul (Nat.mod 2 n) B)).testBit (i*B+w) = X w (i+2) := by
    refine (rot_bit s (Nat.mod_lt 2 hn) hw hi).trans ?_
    rw [ZMod.natCast_mod]; simp
  generalize Nat.shiftRight (dbl n B V) (Nat.mul (Nat.sub n 1) B) = a' at a ⊢
  generalize Nat.shiftRight (dbl n B V) (Nat.mul (Nat.mod 1 n) B) = c' at c ⊢
  generalize Nat.shiftRight (dbl n B V) (Nat.mul (Nat.mod 2 n) B) = d' at d ⊢
  change ((((V ^^^ (c' ||| d')) &&& a') ||| ((a' ^^^ (2^(n*B)-1)) &&&
    ((c' ^^^ (2^(n*B)-1)) ||| ((V ^^^ (2^(n*B)-1)) &&& d')))) &&& (2^(n*B)-1)).testBit _ = _
  rw [and_full p, F_apply]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, a, c, d, q, s.bit w hw i hi]

noncomputable def run (n B E T : ℕ) : ℕ → ℕ :=
  Nat.rec (fun V => V) (fun _ ih V => forceN (step n B E V) ih) T

theorem run_sem {n B : ℕ} (hn : 0 < n) (T : ℕ) {V : ℕ} {X : ℕ → Row n} (s : Sem n B V X) :
    Sem n B (run n B (2^(n*B)-1) T V) fun w => F^[T] (X w) := by
  induction T generalizing V X with
  | zero => exact s
  | succ T ih =>
    change Sem n B (forceN (step n B (2^(n*B)-1) V) (run n B (2^(n*B)-1) T)) _
    rw [forceN_eq]
    exact ih (step_sem hn s)

/-! Comparing rows. -/

noncomputable def spread (B k D : ℕ) : ℕ :=
  Nat.rec D (fun j ih => forceN ih fun E => Nat.lor E (Nat.shiftRight E (Nat.mul (Nat.pow 2 j) B))) k

theorem spread_bit (B k D p : ℕ) : (spread B k D).testBit p = true ↔
    ∃ i < 2^k, D.testBit (i*B+p) = true := by
  induction k generalizing p with
  | zero => simp [spread]
  | succ k ih =>
    change (forceN (spread B k D) fun E => E ||| (E >>> (2^k*B))).testBit p = true ↔ _
    rw [forceN_eq, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, ih, ih]
    constructor
    · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
      · exact ⟨i, by rw [pow_succ]; omega, h⟩
      · exact ⟨2^k+i, by rw [pow_succ]; omega, by rw [← h]; congr 1; ring⟩
    · rintro ⟨i,hi,h⟩
      rw [pow_succ] at hi
      by_cases c : i < 2^k
      · exact Or.inl ⟨i,c,h⟩
      · refine Or.inr ⟨i-2^k, by omega, ?_⟩
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
        rw [Nat.add_sub_cancel_left, ← h]; congr 1; ring

/-- Bit w is set when the two rows numbered w differ. At most 32 cells. -/
noncomputable def ne (B U V : ℕ) : ℕ := spread B 5 (Nat.xor U V)

theorem ne_bit {n B U V : ℕ} {X Y : ℕ → Row n} (hn : 0 < n) (le : n ≤ 32) (s : Sem n B U X)
    (t : Sem n B V Y) {w : ℕ} (hw : w < B) : (ne B U V).testBit w = true ↔ X w ≠ Y w := by
  have : NeZero n := ⟨hn.ne'⟩
  change (spread B 5 (U ^^^ V)).testBit w = true ↔ _
  rw [spread_bit, Function.ne_iff]
  constructor
  · rintro ⟨i,-,h⟩
    have hi : i < n := by
      by_contra c
      have l : n*B ≤ i*B+w := (Nat.mul_le_mul_right B (Nat.le_of_not_lt c)).trans (Nat.le_add_right _ _)
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (s.lt.trans_le (Nat.pow_le_pow_right (by decide) l)),
        Nat.testBit_lt_two_pow (t.lt.trans_le (Nat.pow_le_pow_right (by decide) l))] at h
      exact absurd h (by decide)
    rw [Nat.testBit_xor, s.bit w hw i hi, t.bit w hw i hi] at h
    exact ⟨i, by simpa using h⟩
  · rintro ⟨i,h⟩
    refine ⟨i.val, i.val_lt.trans_le le, ?_⟩
    rw [Nat.testBit_xor, s.bit w hw _ i.val_lt, t.bit w hw _ i.val_lt, ZMod.natCast_zmod_val]
    simpa using h

/-! All rows with given high bits. -/

/-- Bit w is bit i of w, for w < 2^m. -/
noncomputable def pattern (m i : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec (Nat.mul ih (Nat.add (Nat.pow 2 (Nat.pow 2 j)) 1))
    (Nat.mul (Nat.pow 2 (Nat.pow 2 j)) (Nat.sub (Nat.pow 2 (Nat.pow 2 j)) 1)) (Nat.beq i j)) m

theorem pattern_spec (m i : ℕ) : pattern m i < 2^2^m ∧
    ∀ w < 2^m, (pattern m i).testBit w = (decide (i < m) && w.testBit i) := by
  induction m with
  | zero => exact ⟨by simp [pattern], fun w _ => by simp [pattern]⟩
  | succ m ih =>
    have two : 2^2^(m+1) = 2^2^m * 2^2^m := by rw [pow_succ, mul_two, pow_add]
    have pos : 0 < 2^2^m := Nat.pow_pos (by decide)
    have bound {a b : ℕ} (ha : a < 2^2^m) (hb : b < 2^2^m) : 2^2^m*a+b < 2^2^(m+1) := by
      rw [two]
      calc 2^2^m*a+b < 2^2^m*a+2^2^m := by omega
        _ = 2^2^m*(a+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ha
    by_cases c : i = m
    · subst c
      have e : pattern (i+1) i = 2^2^i * (2^2^i-1) + 0 := by
        change @Bool.rec (fun _ => ℕ) _ _ (Nat.beq i i) = _
        rw [Nat.beq_refl]; rfl
      rw [e]
      refine ⟨bound (Nat.sub_lt pos (by decide)) pos, fun w hw => ?_⟩
      rw [Nat.testBit_two_pow_mul_add _ pos, decide_eq_true (Nat.lt_succ_self i), Bool.true_and]
      rw [pow_succ] at hw
      split
      · next h => rw [Nat.zero_testBit, Nat.testBit_lt_two_pow h]
      · next h =>
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
    · have e : pattern (m+1) i = 2^2^m * pattern m i + pattern m i := by
        change @Bool.rec (fun _ => ℕ) (pattern m i * (2^2^m+1)) _ (Nat.beq i m) = _
        rw [show Nat.beq i m = false from Bool.eq_false_iff.mpr fun h => c (Nat.eq_of_beq_eq_true h)]
        change pattern m i * (2^2^m+1) = _
        ring
      rw [e]
      refine ⟨bound ih.1 ih.1, fun w hw => ?_⟩
      have im : decide (i < m+1) = decide (i < m) := by
        congr 1; apply propext; omega
      rw [Nat.testBit_two_pow_mul_add _ ih.1, im]
      rw [pow_succ] at hw
      split
      · next h => exact ih.2 w h
      · next h =>
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
        rw [Nat.add_sub_cancel_left, ih.2 r (by omega)]
        by_cases l : i < m
        · rw [Nat.testBit_two_pow_add_gt l]
        · rw [decide_eq_false l, Bool.false_and, Bool.false_and]

noncomputable def column (m c i : ℕ) : ℕ :=
  Bool.rec (Bool.rec 0 (Nat.sub (Nat.pow 2 (Nat.pow 2 m)) 1) (Nat.testBit c (Nat.sub i m)))
    (pattern m i) (Nat.blt i m)

theorem column_spec (m c i : ℕ) : column m c i < 2^2^m ∧
    ∀ w < 2^m, (column m c i).testBit w = (2^m*c+w).testBit i := by
  have pos : 0 < 2^2^m := Nat.pow_pos (by decide)
  by_cases h : i < m
  · have e : column m c i = pattern m i := by
      unfold column; rw [show Nat.blt i m = true from Nat.ble_eq_true_of_le h]
    rw [e]
    refine ⟨(pattern_spec m i).1, fun w hw => ?_⟩
    rw [(pattern_spec m i).2 w hw, decide_eq_true h, Nat.testBit_two_pow_mul_add _ hw, ite_eq_left h,
      Bool.true_and]
  · have e : column m c i = @Bool.rec (fun _ => ℕ) 0 (2^2^m-1) (c.testBit (i-m)) := by
      unfold column
      rw [show Nat.blt i m = false from Bool.eq_false_iff.mpr fun t => h (Nat.le_of_ble_eq_true t)]
      rfl
    rw [e]
    constructor
    · cases c.testBit (i-m)
      · exact pos
      · exact Nat.sub_lt pos (by decide)
    · intro w hw
      rw [Nat.testBit_two_pow_mul_add _ hw, ite_eq_right h]
      cases c.testBit (i-m)
      · exact Nat.zero_testBit w
      · change (2^2^m-1).testBit w = true
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true hw]

noncomputable def start (m c n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Nat.add (Nat.mul (Nat.pow 2 (Nat.mul i (Nat.pow 2 m))) (column m c i)) ih) n

/-- The row whose cells are the bits of w. -/
def row (n w : ℕ) : Row n := fun i => w.testBit i.val

theorem start_spec (m c n : ℕ) : start m c n < 2^(n*2^m) ∧
    ∀ w < 2^m, ∀ i < n, (start m c n).testBit (i*2^m+w) = (2^m*c+w).testBit i := by
  induction n with
  | zero => exact ⟨by simp [start], fun w _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have e : start m c (n+1) = 2^(n*2^m) * column m c n + start m c n := rfl
    have col := column_spec m c n
    rw [e]
    constructor
    · rw [Nat.add_mul, pow_add, Nat.one_mul]
      calc _ < 2^(n*2^m) * column m c n + 2^(n*2^m) := Nat.add_lt_add_left ih.1 _
        _ = 2^(n*2^m) * (column m c n + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ col.1
    · intro w hw i hi
      rw [Nat.testBit_two_pow_mul_add _ ih.1]
      by_cases h : i < n
      · rw [ite_eq_left (index_lt h hw), ih.2 w hw i h]
      · have : i = n := by omega
        subst this
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, col.2 w hw]

theorem start_sem {m c n : ℕ} : Sem n (2^m) (start m c n) fun w => row n (2^m*c+w) := by
  refine ⟨(start_spec m c n).1, fun w hw i hi => ?_⟩
  rw [(start_spec m c n).2 w hw i hi, row, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

theorem row_surjective {n : ℕ} [NeZero n] (x : Row n) : ∃ w < 2^n, row n w = x := by
  let w := Nat.ofBits fun i : Fin n => x (i.val : ZMod n)
  refine ⟨w, Nat.ofBits_lt_two_pow _, ?_⟩
  funext i
  rw [row, Nat.testBit_ofBits_lt _ _ i.val_lt]
  simp

end LeanGCT.Wide
