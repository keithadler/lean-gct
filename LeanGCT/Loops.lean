module
public import LeanGCT.Tables
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.IsCoprime

/-! Loops of Rule 7739 compared with the loops of its composite with a shift. -/
@[expose] public section
namespace LeanGCT.Wide
open Twins Walk Function

/-! Two reasons for equal loop lengths. -/
section periods
variable {X : Type} {S : Equiv.Perm X} {F : X → X}

theorem iter_shift (comm : ∀ (k : ℤ) x, F ((S^k) x) = (S^k) (F x)) (m : ℕ) (k : ℤ) (x : X) :
    F^[m] ((S^k) x) = (S^k) (F^[m] x) :=
  ((show Semiconj (S^k) F F from fun x => (comm k x).symm).iterate_right m x).symm

theorem iter_back (comm : ∀ (k : ℤ) x, F ((S^k) x) = (S^k) (F x)) (m : ℕ) (x : X) :
    (fun y => (S^(-1:ℤ)) (F y))^[m] x = (S^(-(m:ℤ))) (F^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', ih, comm, iterate_succ_apply', ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; push_cast; ring

theorem back_fixed (comm : ∀ (k : ℤ) x, F ((S^k) x) = (S^k) (F x)) (m : ℕ) (x : X) :
    (fun y => (S^(-1:ℤ)) (F y))^[m] x = x ↔ F^[m] x = (S^(m:ℤ)) x := by
  rw [iter_back comm, zpow_neg, Equiv.Perm.inv_eq_iff_eq]

theorem iter_mul (comm : ∀ (k : ℤ) x, F ((S^k) x) = (S^k) (F x)) {L : ℕ} {d : ℤ} {x : X}
    (h : F^[L] x = (S^d) x) (m : ℕ) : F^[L*m] x = (S^(d*m)) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, iterate_add_apply, h, iter_shift comm, ih, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; push_cast; ring

theorem fixed_mul {a : ℤ} {x : X} (h : (S^a) x = x) (k : ℤ) : (S^(a*k)) x = x := by
  rw [zpow_mul]; exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h k

theorem fixed_coprime {d q m : ℤ} {x : X} (c : IsCoprime d q) (hq : (S^q) x = x)
    (h : (S^(d*m)) x = x) : (S^m) x = x := by
  obtain ⟨u,v,e⟩ := c
  have : m = q*(v*m) + d*m*u := by linear_combination (-m)*e
  rw [this, zpow_add, Equiv.Perm.mul_apply, fixed_mul h u, fixed_mul hq]

/-- F^L = S^d at x, where d and L-d are prime to a period q of x. -/
theorem same_coprime (comm : ∀ (k : ℤ) x, F ((S^k) x) = (S^k) (F x)) {L : ℕ} {d q : ℤ} {x : X}
    (hq : (S^q) x = x) (h : F^[L] x = (S^d) x) (c1 : IsCoprime d q) (c2 : IsCoprime (L-d) q)
    (m : ℕ) : F^[m] x = x ↔ (fun y => (S^(-1:ℤ)) (F y))^[m] x = x := by
  rw [back_fixed comm]
  have a := iter_mul comm h m
  constructor
  · intro t
    have b : F^[L*m] x = x := by rw [Nat.mul_comm, iterate_mul]; exact iterate_fixed t L
    have s := fixed_coprime c1 hq (a.symm.trans b)
    rw [t, s]
  · intro t
    have b := iter_mul comm t L
    rw [Nat.mul_comm, a] at b
    have s : (S^(((L:ℤ)-d)*m)) x = x := by
      rw [show ((L:ℤ)-d)*m = -(d*m) + m*L by ring, zpow_add, Equiv.Perm.mul_apply, ← b,
        ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    rw [t, fixed_coprime c2 hq s]

/-- F^6 = S^3 at x, and neither F^2 x nor F^3 x is a shift of x. -/
theorem same_six (comm : ∀ (k : ℤ) x, F ((S^k) x) = (S^k) (F x)) {x : X}
    (h : F^[6] x = (S^(3:ℤ)) x) (h2 : ∀ k : ℤ, F^[2] x ≠ (S^k) x) (h3 : ∀ k : ℤ, F^[3] x ≠ (S^k) x)
    (m : ℕ) : F^[m] x = x ↔ (fun y => (S^(-1:ℤ)) (F y))^[m] x = x := by
  rw [back_fixed comm]
  let T (r : ℕ) := ∃ k : ℤ, F^[r] x = (S^k) x
  have add {a b : ℕ} : T a → T b → T (a+b) := by
    rintro ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨l+k, by rw [iterate_add_apply, hl, iter_shift comm, hk, zpow_add, Equiv.Perm.mul_apply]⟩
  have drop {a : ℕ} : T (a+6) → T a := by
    rintro ⟨k,hk⟩
    rw [iterate_add_apply, h, iter_shift comm] at hk
    refine ⟨-3+k, ?_⟩
    rw [zpow_add, Equiv.Perm.mul_apply, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
  have n2 : ¬T 2 := fun ⟨k,hk⟩ => h2 k hk
  have n3 : ¬T 3 := fun ⟨k,hk⟩ => h3 k hk
  have six : ∀ m, T m → 6 ∣ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t
      by_cases c : m < 6
      · interval_cases m
        · exact dvd_zero 6
        · exact absurd (add t t) n2
        · exact absurd t n2
        · exact absurd t n3
        · have a : T (2+6) := add (a:=4) (b:=4) t t
          exact absurd (drop a) n2
        · have a : T (4+6) := add (a:=5) (b:=5) t t
          have b : T (2+6) := add (a:=4) (b:=4) (drop a) (drop a)
          exact absurd (drop b) n2
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt c)
        exact (Nat.dvd_add_left (dvd_refl 6)).mpr (ih r (by omega) (drop t))
  constructor
  · intro t
    obtain ⟨i,rfl⟩ := six m ⟨0, by simpa using t⟩
    have a := (iter_mul comm h i).symm.trans t
    rw [t, show ((6*i:ℕ):ℤ) = 3*i*2 by push_cast; ring, fixed_mul a]
  · intro t
    obtain ⟨i,rfl⟩ := six m ⟨_,t⟩
    have a := iter_mul comm h i
    have b : (S^(3*(i:ℤ))) x = x := by
      have u := congrArg (S^(-(3*(i:ℤ)))) (a.symm.trans t)
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at u
      rw [show -(3*(i:ℤ)) + ((6*i:ℕ):ℤ) = 3*i by push_cast; ring] at u
      simpa using u.symm
    rw [a, b]
end periods

/-! The shift of a ring, and the certificate that Lean evaluates. -/

def shift (n : ℕ) : Equiv.Perm (Row n) := Equiv.arrowCongr (Equiv.subRight 1) (Equiv.refl _)

theorem shift_apply {n : ℕ} (x : Row n) (i : ZMod n) : shift n x i = x (i+1) := rfl

theorem shift_zpow {n : ℕ} (k : ℤ) (x : Row n) (i : ZMod n) :
    ((shift n)^k) x i = x (i + (k : ZMod n)) := by
  induction k generalizing x i with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, shift_apply]
    congr 1; push_cast; ring
  | pred k ih =>
    have e (x : Row n) (i : ZMod n) : (shift n)⁻¹ x i = x (i-1) := by
      conv_rhs => rw [← (shift n).apply_symm_apply x]
      rw [shift_apply, sub_add_cancel]; rfl
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, e]
    congr 1; push_cast; ring

theorem act_shift {k n : ℕ} (f : (Fin k → Bool) → Bool) (e : ℤ) (x : Row n) :
    act f (((shift n)^e) x) = ((shift n)^e) (act f x) := by
  funext i
  rw [shift_zpow]
  simp only [act, shift_zpow]
  congr 1; funext j; congr 1; ring

theorem from_eq {n : ℕ} (e : ℕ) (x : Row n) : from_ e x = ((shift n)^(e:ℤ)) x := by
  funext i; rw [shift_zpow]; simp [from_]

theorem from_mod {n : ℕ} (e : ℕ) : (from_ (e % n) : Row n → Row n) = from_ e := by
  funext x i; simp [from_]

/-- What the tables show about a row after the transient steps. -/
def Good {n : ℕ} (y : Row n) : Prop :=
  F^[2] y = from_ 1 y ∨
  (F^[6] y = from_ 3 y ∧ (¬3 ∣ n ∨ ∀ e < n, F^[2] y ≠ from_ e y ∧ F^[3] y ≠ from_ e y)) ∨
  (from_ 11 y = y ∧ (F^[3] y = from_ 1 y ∨ F^[3] y = from_ 2 y))

theorem Good.same {n : ℕ} [NeZero n] {y : Row n} (h : Good y) (m : ℕ) :
    F^[m] y = y ↔ (fun y => ((shift n)^(-1:ℤ)) (F y))^[m] y = y := by
  have comm (k : ℤ) (x : Row n) : F (((shift n)^k) x) = ((shift n)^k) (F x) := act_shift _ k x
  have full : ((shift n)^(n:ℤ)) y = y := by funext i; rw [shift_zpow]; simp
  rcases h with h | ⟨h,c⟩ | ⟨q,h⟩
  · rw [from_eq] at h
    exact same_coprime comm full h (by simpa using isCoprime_one_left)
      (by norm_num [isCoprime_one_left]) m
  · rw [from_eq] at h
    rcases c with c | c
    · have p : IsCoprime (3:ℤ) n := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr c
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
      exact same_coprime comm full h p (by norm_num; exact p) m
    · have lift (k : ℤ) : ∃ e < n, ((shift n)^k) y = from_ e y := by
        refine ⟨(k : ZMod n).val, ZMod.val_lt _, ?_⟩
        funext i; rw [shift_zpow]; simp [from_]
      refine same_six comm h (fun k t => ?_) (fun k t => ?_) m
      · obtain ⟨e,he,t'⟩ := lift k
        exact (c e he).1 (t.trans t')
      · obtain ⟨e,he,t'⟩ := lift k
        exact (c e he).2 (t.trans t')
  · rw [from_eq] at q
    rcases h with h | h <;> rw [from_eq] at h
    · exact same_coprime comm q h (by norm_num) (by norm_num) m
    · exact same_coprime comm q h (by norm_num) (by norm_num) m

/-- Rows whose second or third image is one of their shifts. -/
noncomputable def turned (n B E e0 V F2 F3 : ℕ) : ℕ :=
  Nat.rec e0 (fun e ih => forceN ih fun A => forceN (turn n B E e V) fun S =>
    Nat.land A (Nat.land (ne B F2 S) (ne B F3 S))) n

noncomputable def check (n m T c : ℕ) : Bool :=
  let B := Nat.pow 2 m
  let E := Nat.sub (Nat.pow 2 (Nat.mul n B)) 1
  let e0 := Nat.sub (Nat.pow 2 B) 1
  forceN (run n B E T (start m c n)) fun V =>
  forceN (run n B E 2 V) fun F2 =>
  forceN (run n B E 1 F2) fun F3 =>
  forceN (run n B E 3 F3) fun F6 =>
  forceN (ne B F2 (turn n B E (Nat.mod 1 n) V)) fun a1 =>
  forceN (ne B F6 (turn n B E (Nat.mod 3 n) V)) fun a2 =>
  forceN (Bool.rec e0 (turned n B E e0 V F2 F3) (Nat.beq (Nat.mod n 3) 0)) fun g =>
  forceN (Nat.lor (ne B (turn n B E (Nat.mod 11 n) V) V)
    (Nat.land (ne B F3 (turn n B E (Nat.mod 1 n) V)) (ne B F3 (turn n B E (Nat.mod 2 n) V)))) fun a3 =>
  Nat.beq (Nat.land (Nat.land a1 (Nat.land (Nat.lor a2 (Nat.xor g e0)) a3)) e0) 0

theorem turned_spec {n B V F2 F3 : ℕ} {X Y Z : ℕ → Row n} (le : n ≤ 32)
    (s : Sem n B V X) (s2 : Sem n B F2 Y) (s3 : Sem n B F3 Z) {w : ℕ} (hw : w < B) (k : ℕ)
    (hk : k ≤ n) (h : (Nat.rec (2^B-1) (fun e ih => forceN ih fun A =>
      forceN (turn n B (2^(n*B)-1) e V) fun S =>
        Nat.land A (Nat.land (ne B F2 S) (ne B F3 S))) k : ℕ).testBit w = true) :
    ∀ e < k, Y w ≠ from_ e (X w) ∧ Z w ≠ from_ e (X w) := by
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    simp only [forceN_eq] at h ih
    have h := (Nat.testBit_and _ _ _).symm.trans h
    rw [Bool.and_eq_true] at h
    have h2 := (Nat.testBit_and _ _ _).symm.trans h.2
    rw [Bool.and_eq_true] at h2
    have t := turn_sem s (e := k) (by omega)
    intro e he
    by_cases c : e < k
    · exact ih (by omega) h.1 e c
    · have : e = k := by omega
      subst this
      exact ⟨(ne_bit (by omega) le s2 t hw).mp h2.1, (ne_bit (by omega) le s3 t hw).mp h2.2⟩

theorem check_spec {n m T c : ℕ} (hn : 0 < n) (le : n ≤ 32) (h : check n m T c = true)
    {w : ℕ} (hw : w < 2^m) : Good (F^[T] (row n (2^m*c+w))) := by
  simp only [check, forceN_eq] at h
  have V := run_sem hn T (start_sem (n := n) (m := m) (c := c))
  have F2 := run_sem hn 2 V
  have F3 := run_sem hn 1 F2
  have F6 := run_sem hn 3 F3
  have tu (e : ℕ) := turn_sem V (e := e % n) (Nat.mod_lt _ hn)
  have b := congrArg (fun z => Nat.testBit z w) (Nat.eq_of_beq_eq_true h)
  have q : (2^2^m-1).testBit w = true := by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  have b := (Nat.testBit_and _ _ _).symm.trans (b.trans (Nat.zero_testBit w))
  rw [show (Nat.sub (Nat.pow 2 (Nat.pow 2 m)) 1).testBit w = true from q, Bool.and_true] at b
  have b := (Nat.testBit_and _ _ _).symm.trans b
  rw [Bool.and_eq_false_iff] at b
  have b : _ ∨ _ := b.imp_right fun b => Bool.and_eq_false_iff.mp ((Nat.testBit_and _ _ _).symm.trans b)
  have no {U V : ℕ} {X Y : ℕ → Row n} (s : Sem n (2^m) U X) (t : Sem n (2^m) V Y)
      (h : (ne (2^m) U V).testBit w = false) : X w = Y w := by
    by_contra c
    rw [(ne_bit hn le s t hw).mpr c] at h
    exact absurd h (by decide)
  generalize hy : F^[T] (row n (2^m*c+w)) = y
  rcases b with b | b | b
  · left
    have := no F2 (tu 1) b
    simp only [hy, from_mod] at this
    exact this
  · right; left
    have b := (Nat.testBit_or _ _ _).symm.trans b
    rw [Bool.or_eq_false_iff] at b
    have a := no F6 (tu 3) b.1
    simp only [hy, from_mod, ← iterate_add_apply] at a
    refine ⟨a, ?_⟩
    by_cases d : 3 ∣ n
    · right
      have g := (Nat.testBit_xor _ _ _).symm.trans b.2
      rw [show (Nat.sub (Nat.pow 2 (Nat.pow 2 m)) 1).testBit w = true from q,
        show Nat.beq (Nat.mod n 3) 0 = true from (congrArg (Nat.beq · 0) (Nat.mod_eq_zero_of_dvd d))] at g
      have key : ∀ t : Bool, xor t true = false → t = true := by decide
      have := turned_spec le V F2 F3 hw n le_rfl (key _ g)
      simp only [hy, ← iterate_add_apply] at this
      exact this
    · exact Or.inl d
  · right; right
    have b := (Nat.testBit_or _ _ _).symm.trans b
    rw [Bool.or_eq_false_iff] at b
    have a := no (tu 11) V b.1
    have b := (Nat.testBit_and _ _ _).symm.trans b.2
    rw [Bool.and_eq_false_iff] at b
    simp only [hy, from_mod] at a
    refine ⟨a, b.imp (fun b => ?_) fun b => ?_⟩
    · have := no F3 (tu 1) b
      simp only [hy, from_mod, ← iterate_add_apply] at this
      exact this
    · have := no F3 (tu 2) b
      simp only [hy, from_mod, ← iterate_add_apply] at this
      exact this

/-- Rule 14125 is Rule 7739 read backwards, which is S^-1 F up to reflection. -/
theorem reversed {n : ℕ} (x : Row n) :
    (fun i => ((shift n)^(-1:ℤ)) (F x) (-i)) = act (rule4 14125) (fun i => x (-i)) := by
  funext i
  rw [shift_zpow]
  have e1 : -i + ((-1:ℤ) : ZMod n) = -i-1 := by push_cast; ring
  rw [e1]
  have v (j : ℕ) (hj : j < 4) : ((⟨j,hj⟩ : Fin 4).val : ZMod n) = (j : ZMod n) := rfl
  simp only [act, rule4]
  have a0 : -i - 1 - 1 + ((0 : Fin 4).val : ZMod n) = -i-2 := by simp; ring
  have a1 : -i - 1 - 1 + ((1 : Fin 4).val : ZMod n) = -i-1 := by simp
  have a2 : -i - 1 - 1 + ((2 : Fin 4).val : ZMod n) = -i := by
    change _ + ((2:ℕ):ZMod n) = _; push_cast; ring
  have a3 : -i - 1 - 1 + ((3 : Fin 4).val : ZMod n) = -i+1 := by
    change _ + ((3:ℕ):ZMod n) = _; push_cast; ring
  have b0 : -(i - 1 + ((0 : Fin 4).val : ZMod n)) = -i+1 := by simp; ring
  have b1 : -(i - 1 + ((1 : Fin 4).val : ZMod n)) = -i := by simp
  have b2 : -(i - 1 + ((2 : Fin 4).val : ZMod n)) = -i-1 := by
    change -(_ + ((2:ℕ):ZMod n)) = _; push_cast; ring
  have b3 : -(i - 1 + ((3 : Fin 4).val : ZMod n)) = -i-2 := by
    change -(_ + ((3:ℕ):ZMod n)) = _; push_cast; ring
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  cases x (-i-2) <;> cases x (-i-1) <;> cases x (-i) <;> cases x (-i+1) <;> rfl

theorem reflect_shifted (n : ℕ) :
    Conjugate (fun x : Row n => ((shift n)^(-1:ℤ)) (F x)) (act (rule4 14125)) :=
  ⟨Equiv.arrowCongr (Equiv.neg _) (Equiv.refl _), fun x => by
    have := reversed x
    funext i
    exact congrFun this i⟩

/-- If every row is good after T steps, Rules 7739 and 14125 have isomorphic graphs. -/
theorem agree {n T : ℕ} (hn : 0 < n) (h : ∀ x : Row n, Good (F^[T] x)) :
    Conjugate (act (n:=n) (rule4 7739)) (act (rule4 14125)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have d : Conjugate (F (n:=n)) fun x => ((shift n)^(-1:ℤ)) (F x) := by
    refine Drift.conjugate (shift n) F (-1) (fun x => ?_) fun x hx m => ?_
    · have := act_shift (rule4 7739) 1 x
      simpa using this
    · obtain ⟨p,pos,hp⟩ := hx
      have : F^[T] (F^[p*T-T] x) = x := by
        rw [← iterate_add_apply, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left T pos)]
        exact hp.mul_const T
      have g := h (F^[p*T-T] x)
      rw [this] at g
      exact g.same m
  obtain ⟨e,he⟩ := d
  obtain ⟨e',he'⟩ := reflect_shifted n
  exact ⟨e.trans e', fun x => by
    change e' (e (F x)) = _
    rw [he, he']; rfl⟩

theorem agree_of_checks {n m T : ℕ} (hn : 0 < n) (le : n ≤ 32) (hm : m ≤ n)
    (h : ∀ c < 2^(n-m), check n m T c = true) :
    Conjugate (act (n:=n) (rule4 7739)) (act (rule4 14125)) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine agree hn (T := T) fun x => ?_
  obtain ⟨w,hw,rfl⟩ := row_surjective x
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have := check_spec hn le (h (w / 2^m) (by
    rw [Nat.div_lt_iff_lt_mul pos, ← pow_add, Nat.sub_add_cancel hm]; exact hw)) (Nat.mod_lt w pos)
  rwa [Nat.div_add_mod] at this

/-! Width 25. Rows fixed by five steps of the composite, and by five steps of the rule. -/

noncomputable def marks (m c : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun x _ ih => Nat.lor (Bool.rec 0 (Nat.pow 2 (Nat.mod x (Nat.pow 2 m)))
    (Nat.beq (Nat.div x (Nat.pow 2 m)) c)) ih) l

theorem marks_spec {m c w : ℕ} (l : List ℕ) (h : (marks m c l).testBit w = true) : 2^m*c+w ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [marks])
  | cons x l ih =>
    have h := (Nat.testBit_or _ _ _).symm.trans h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · cases e : Nat.beq (Nat.div x (Nat.pow 2 m)) c with
      | false => rw [e] at h; exact absurd h (by simp)
      | true =>
        rw [e] at h
        have h : (2^(x % 2^m)).testBit w = true := h
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        have e : x / 2^m = c := Nat.eq_of_beq_eq_true e
        rw [← e, ← h, Nat.div_add_mod]
        exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

noncomputable def fixedIn (m c : ℕ) (l : List ℕ) : Bool :=
  let B := Nat.pow 2 m
  let E := Nat.sub (Nat.pow 2 (Nat.mul 25 B)) 1
  let e0 := Nat.sub (Nat.pow 2 B) 1
  forceN (start m c 25) fun V =>
  Nat.beq (Nat.land (Nat.lor (ne B (run 25 B E 5 V) (turn 25 B E 5 V)) (marks m c l)) e0) e0

theorem fixedIn_spec {m c : ℕ} {l : List ℕ} (h : fixedIn m c l = true) {w : ℕ} (hw : w < 2^m)
    (f : F^[5] (row 25 (2^m*c+w)) = from_ 5 (row 25 (2^m*c+w))) : 2^m*c+w ∈ l := by
  simp only [fixedIn, forceN_eq] at h
  have V := start_sem (n := 25) (m := m) (c := c)
  have q : (2^2^m-1).testBit w = true := by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  have b := (congrArg (fun z => Nat.testBit z w) (Nat.eq_of_beq_eq_true h)).trans q
  have b := (Nat.testBit_and _ _ _).symm.trans b
  rw [Bool.and_eq_true] at b
  have b := (Nat.testBit_or _ _ _).symm.trans b.1
  rw [Bool.or_eq_true] at b
  rcases b with b | b
  · exact absurd f ((ne_bit (by decide) (by decide) (run_sem (by decide) 5 V)
      (turn_sem V (by decide)) hw).mp b)
  · exact marks_spec l b

/-- If more rows return after five steps of F than after five steps of S^-1 F, the rules differ. -/
theorem differ {m : ℕ} (hm : m ≤ 25) (l l' : List ℕ) (len : l.length < l'.length)
    (h : ∀ c < 2^(25-m), fixedIn m c l = true) (nodup : (l'.map (row 25)).Nodup)
    (fix : ∀ w ∈ l', F^[5] (row 25 w) = row 25 w) :
    ¬Conjugate (act (n:=25) (rule4 7739)) (act (rule4 14125)) := by
  classical
  intro ⟨e,he⟩
  obtain ⟨r,hr⟩ := reflect_shifted 25
  let p := e.trans r.symm
  have hp (x : Row 25) : p (F x) = ((shift 25)^(-1:ℤ)) (F (p x)) := by
    apply r.injective
    rw [hr]
    simp only [p, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact he x
  have it (k : ℕ) (x : Row 25) : p (F^[k] x) = (fun y => ((shift 25)^(-1:ℤ)) (F y))^[k] (p x) :=
    (show Semiconj p F (fun y => ((shift 25)^(-1:ℤ)) (F y)) from hp).iterate_right k x
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have sub : (l'.map (row 25)).toFinset.image p ⊆ (l.map (row 25)).toFinset := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have t := it 5 (row 25 w)
    rw [fix w hw] at t
    have t := (back_fixed (fun k x => act_shift _ k x) 5 _).mp t.symm
    obtain ⟨v,hv,e⟩ := row_surjective (p (row 25 w))
    rw [← e, ← from_eq 5] at t
    have := fixedIn_spec (h (v / 2^m) (by
      rw [Nat.div_lt_iff_lt_mul pos, ← pow_add, Nat.sub_add_cancel hm]; exact hv))
      (Nat.mod_lt v pos) (by rw [Nat.div_add_mod]; exact t)
    rw [Nat.div_add_mod] at this
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,this,e⟩)
  have a := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ p.injective, List.toFinset_card_of_nodup nodup,
    List.length_map] at a
  have b := (l.map (row 25)).toFinset_card_le
  rw [List.length_map] at b
  omega

/-! Assembling the blocks. -/

def Between (P : ℕ → Prop) (a b : ℕ) : Prop := ∀ c, a ≤ c → c < b → P c

theorem Between.nil (P : ℕ → Prop) (a : ℕ) : Between P a a := fun c h h' => by omega

theorem Between.snoc {P : ℕ → Prop} {a b : ℕ} (h : Between P a b) (t : P b) : Between P a (b+1) :=
  fun c ha hb => by
    rcases Nat.lt_or_ge c b with l | l
    · exact h c ha l
    · rwa [show c = b by omega]

theorem Between.join {P : ℕ → Prop} {a b c : ℕ} (h : Between P a b) (h' : Between P b c) :
    Between P a c := fun i ha hb => by
  rcases Nat.lt_or_ge i b with l | l
  · exact h i ha l
  · exact h' i l hb

theorem Between.all {P : ℕ → Prop} {b : ℕ} (h : Between P 0 b) : ∀ c < b, P c :=
  fun c hc => h c (Nat.zero_le c) hc

end LeanGCT.Wide
