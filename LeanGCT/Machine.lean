module
public import LeanGCT.Certificate

/-! One matrix step on a vector packed into a single number, by shifts, masks and sums.
Lean's kernel does such arithmetic natively, so a long run needs few reductions. -/
@[expose] public section
namespace LeanGCT.Walk
open Finset

/-- Digits x 0, x 1, ... in blocks of B bits. -/
def enc (B n : ℕ) (x : ℕ → ℕ) : ℕ := ∑ v ∈ range n, 2^(B*v) * x v

theorem enc_congr {B n : ℕ} {x y : ℕ → ℕ} (h : ∀ i < n, x i = y i) : enc B n x = enc B n y :=
  Finset.sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem enc_add (B m n : ℕ) (x : ℕ → ℕ) :
    enc B (m+n) x = enc B m x + 2^(B*m) * enc B n fun i => x (m+i) := by
  rw [enc, Finset.sum_range_add, enc, enc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.mul_add, pow_add, mul_assoc]

theorem enc_succ (B n : ℕ) (x : ℕ → ℕ) : enc B (n+1) x = 2^B * enc B n (fun i => x (i+1)) + x 0 := by
  rw [Nat.add_comm n 1, enc_add, Nat.add_comm]
  simp only [Nat.add_comm 1]
  simp [enc]

theorem enc_sum (B n : ℕ) (x y : ℕ → ℕ) : enc B n x + enc B n y = enc B n fun i => x i + y i := by
  simp only [enc, mul_add, Finset.sum_add_distrib]

theorem enc_scale (B n c : ℕ) (x : ℕ → ℕ) : c * enc B n x = enc B n fun i => c * x i := by
  rw [enc, enc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem enc_zero (B n : ℕ) : enc B n (fun _ => 0) = 0 := by simp [enc]

theorem enc_extend {B m n : ℕ} (h : m ≤ n) {x : ℕ → ℕ} (z : ∀ i, m ≤ i → x i = 0) :
    enc B n x = enc B m x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [enc_add, enc_congr (B := B) (n := d) (y := fun _ => 0) (fun i _ => z (m+i) (by omega)),
    enc_zero, Nat.mul_zero, Nat.add_zero]

theorem enc_lt {B : ℕ} (n : ℕ) {x : ℕ → ℕ} (h : ∀ i, x i < 2^B) : enc B n x < 2^(B*n) := by
  induction n generalizing x with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_succ, Nat.mul_succ, pow_add]
    have a := ih (x := fun i => x (i+1)) fun i => h _
    have b := h 0
    have c : 2^B * (enc B n (fun i => x (i+1)) + 1) ≤ 2^B * 2^(B*n) := Nat.mul_le_mul_left _ a
    rw [Nat.mul_comm (2^(B*n))]
    rw [Nat.mul_add] at c
    omega

theorem enc_and {B : ℕ} (n : ℕ) {x y : ℕ → ℕ} (hx : ∀ i, x i < 2^B) (hy : ∀ i, y i < 2^B) :
    enc B n x &&& enc B n y = enc B n fun i => x i &&& y i := by
  induction n generalizing x y with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_succ, enc_succ, enc_succ, and_split (hx 0) (hy 0), ih (fun i => hx _) fun i => hy _]

/-- The digit mask of a test. -/
def sieve (B : ℕ) (p : ℕ → Bool) (i : ℕ) : ℕ := Bool.rec 0 (2^B-1) (p i)

theorem sieve_lt (B : ℕ) (p : ℕ → Bool) (i : ℕ) : sieve B p i < 2^B := by
  have := Nat.pow_pos (n := B) (show 0 < 2 by decide)
  unfold sieve
  cases p i
  · exact this
  · exact Nat.sub_lt this (by decide)

theorem enc_sieve {B : ℕ} (n : ℕ) {x : ℕ → ℕ} (p : ℕ → Bool) (hx : ∀ i, x i < 2^B) :
    enc B n x &&& enc B n (sieve B p) = enc B n fun i => if p i then x i else 0 := by
  rw [enc_and n hx (sieve_lt B p)]
  apply enc_congr
  intro i _
  unfold sieve
  cases h : p i
  · simp
  · simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hx i)]

theorem enc_shift {B n : ℕ} (s : ℕ) {x : ℕ → ℕ} (hx : ∀ i, x i < 2^B) (z : ∀ i, n ≤ i → x i = 0) :
    enc B n x >>> (B*s) = enc B n fun i => x (i+s) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    have e : enc B n x = 2^B * enc B n (fun i => x (i+1)) + x 0 := by
      rw [← enc_succ, enc_extend (Nat.le_succ n) z]
    have d : enc B n x >>> B = enc B n fun i => x (i+1) := by
      rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_add_div (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (hx 0), Nat.add_zero]
    rw [show B*(s+1) = B + B*s by ring, Nat.shiftRight_add, d,
      ih (fun i => hx _) fun i hi => z _ (by omega)]
    exact enc_congr fun i _ => by rw [show i+s+1 = i+(s+1) by ring]

theorem enc_digit {B n u : ℕ} {x : ℕ → ℕ} (hx : ∀ i, x i < 2^B) (hu : u < n) :
    digit B u (enc B n x) = x u := digit_sum B x hx hu

/-- Sum the digits of a number by casting out. -/
theorem enc_cast {B n : ℕ} {x : ℕ → ℕ} (h : ∑ i ∈ range n, x i < 2^B-1) :
    enc B n x % (2^B-1) = ∑ i ∈ range n, x i := by
  have one : 2^B ≡ 1 [MOD 2^B-1] := by
    have p := Nat.pow_pos (n := B) (show 0 < 2 by decide)
    have : 2^B = 2^B-1+1 := by omega
    calc 2^B = 2^B-1+1 := this
      _ ≡ 1 [MOD 2^B-1] := Nat.add_modEq_left
  have t : enc B n x ≡ ∑ i ∈ range n, x i [MOD 2^B-1] := by
    apply sum_modEq
    intro i _
    have := (one.pow i).mul_right (x i)
    rwa [one_pow, one_mul, ← pow_mul] at this
  exact Nat.mod_eq_of_modEq t h

/-! Sum neighbouring digits, then close the gaps. -/

def pairs (z : ℕ → ℕ) (i : ℕ) : ℕ := z (2*i) + z (2*i+1)

theorem pairs_iter (q : ℕ) (z : ℕ → ℕ) (i : ℕ) :
    pairs^[q] z i = ∑ a ∈ range (2^q), z (2^q*i+a) := by
  induction q generalizing i with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', pairs, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => congrArg z (by ring)

def even (l i : ℕ) : Bool := Nat.beq (i / 2^l % 2) 0

/-- Blocks of 2^l sums, each followed by a gap of the same size. -/
def gapped (z : ℕ → ℕ) (l i : ℕ) : ℕ :=
  if even l i then pairs z (i / 2^(l+1) * 2^l + i % 2^l) else 0

theorem even_iff (l i : ℕ) : even l i = true ↔ i / 2^l % 2 = 0 := by
  unfold even; exact ⟨Nat.eq_of_beq_eq_true, beq_of⟩
where beq_of {m n : ℕ} (h : m = n) : Nat.beq m n = true := h ▸ Nat.beq_refl m

theorem gapped_zero (z : ℕ → ℕ) (i : ℕ) :
    (if even 0 i then z i + z (i+1) else 0) = gapped z 0 i := by
  unfold gapped
  by_cases h : even 0 i = true
  · have t := (even_iff _ _).mp h
    rw [ite_eq_left h, ite_eq_left h, pairs]
    simp only [pow_zero, Nat.div_one, Nat.zero_add, pow_one, Nat.mul_one, Nat.mod_one,
      Nat.add_zero] at t ⊢
    rw [show 2*(i/2) = i by omega]
  · rw [ite_eq_right h, ite_eq_right h]

theorem split_at (l i : ℕ) : ∃ g e h, e < 2 ∧ h < 2^l ∧ i = 2^l*(2*g+e)+h := by
  have p := Nat.pow_pos (n := l) (show 0 < 2 by decide)
  refine ⟨i/2^l/2, i/2^l%2, i%2^l, Nat.mod_lt _ (by decide), Nat.mod_lt _ p, ?_⟩
  rw [Nat.div_add_mod, Nat.div_add_mod]

theorem gapped_at (z : ℕ → ℕ) {l g e h : ℕ} (he : e < 2) (hh : h < 2^l) :
    gapped z l (2^l*(2*g+e)+h) = if e = 0 then pairs z (g*2^l+h) else 0 := by
  have p := Nat.pow_pos (n := l) (show 0 < 2 by decide)
  have d : (2^l*(2*g+e)+h) / 2^l = 2*g+e := by
    rw [Nat.mul_add_div p, Nat.div_eq_of_lt hh, Nat.add_zero]
  have m : (2^l*(2*g+e)+h) % 2^l = h := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
  have f : (2^l*(2*g+e)+h) / 2^(l+1) = g := by rw [pow_succ, ← Nat.div_div_eq_div_mul, d]; omega
  unfold gapped
  rw [f, m]
  by_cases c : e = 0
  · rw [ite_eq_left c, ite_eq_left ((even_iff _ _).mpr (by rw [d]; omega))]
  · rw [ite_eq_right c, ite_eq_right fun t => by
      have := (even_iff _ _).mp t; rw [d] at this; omega]

theorem gapped_succ (z : ℕ → ℕ) (l i : ℕ) :
    (if even (l+1) i then gapped z l i + gapped z l (i+2^l) else 0) = gapped z (l+1) i := by
  obtain ⟨g,e,h,he,hh,rfl⟩ := split_at (l+1) i
  rw [gapped_at z he hh]
  have p := Nat.pow_pos (n := l+1) (show 0 < 2 by decide)
  have ev : even (l+1) (2^(l+1)*(2*g+e)+h) = true ↔ e = 0 := by
    rw [even_iff, Nat.mul_add_div p, Nat.div_eq_of_lt hh]; omega
  by_cases c : e = 0
  · rw [ite_eq_left c, ite_eq_left (ev.mpr c)]
    subst c
    rw [pow_succ] at hh ⊢
    rcases Nat.lt_or_ge h (2^l) with lt | le
    · rw [show 2^l*2*(2*g+0)+h = 2^l*(2*(2*g)+0)+h by ring,
        show 2^l*(2*(2*g)+0)+h+2^l = 2^l*(2*(2*g)+1)+h by ring,
        gapped_at z (by decide) lt, gapped_at z (by decide) lt, ite_eq_left rfl,
        ite_eq_right (by decide), Nat.add_zero]
      exact congrArg _ (by ring)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      have lt : k < 2^l := by omega
      rw [show 2^l*2*(2*g+0)+(2^l+k) = 2^l*(2*(2*g)+1)+k by ring,
        show 2^l*(2*(2*g)+1)+k+2^l = 2^l*(2*(2*g+1)+0)+k by ring,
        gapped_at z (by decide) lt, gapped_at z (by decide) lt, ite_eq_left rfl,
        ite_eq_right (by decide), Nat.zero_add]
      exact congrArg _ (by ring)
  · rw [ite_eq_right c, ite_eq_right fun t => c (ev.mp t)]

theorem gapped_last {z : ℕ → ℕ} {l i : ℕ} (hz : ∀ i, 2^(l+1) ≤ i → z i = 0) (hi : i < 2^(l+1)) :
    gapped z l i = pairs z i := by
  obtain ⟨g,e,h,he,hh,rfl⟩ := split_at l i
  rw [gapped_at z he hh]
  rw [pow_succ] at hi hz
  have g0 : g = 0 := by
    by_contra t
    have : 2^l*2 ≤ 2^l*(2*g+e) := Nat.mul_le_mul_left _ (by omega)
    omega
  subst g0
  by_cases c : e = 0
  · subst c; rw [ite_eq_left rfl]; exact congrArg _ (by ring)
  · obtain rfl : e = 1 := by omega
    rw [ite_eq_right c, pairs, hz _ (by omega), hz _ (by omega)]

/-! The same on packed numbers. -/

/-- Evaluate a number before passing it on. -/
noncomputable def forceN {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem forceN_eq {β : Type} (n : ℕ) (k : ℕ → β) : forceN n k = k n := by cases n <;> rfl

noncomputable def forceL {β : Type} (l : List ℕ) : (List ℕ → β) → β :=
  List.rec (fun k => k []) (fun x _ ih k => forceN x fun x => ih fun l => k (x :: l)) l

theorem forceL_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => exact (forceN_eq x fun x => forceL xs fun l => k (x :: l)).trans (ih _)

noncomputable def fold (X s e : ℕ) : ℕ := Nat.land (Nat.add X (Nat.shiftRight X s)) e

theorem fold_eq {B n s : ℕ} {x : ℕ → ℕ} (p : ℕ → Bool) (hx : ∀ i, 2 * x i < 2^B)
    (z : ∀ i, n ≤ i → x i = 0) : fold (enc B n x) (B*s) (enc B n (sieve B p)) =
      enc B n fun i => if p i then x i + x (i+s) else 0 := by
  change (enc B n x + enc B n x >>> (B*s)) &&& _ = _
  rw [enc_shift s (fun i => by have := hx i; omega) z, enc_sum, enc_sieve]
  intro i
  have a := hx i
  have b := hx (i+s)
  omega

noncomputable def press (B : ℕ) (es : List ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  List.rec (fun _ X k => k X) (fun e _ ih l X k =>
    ih (Nat.succ l) (fold X (Nat.mul B (2^l)) e) k) es

theorem press_cons (B e l X : ℕ) (es : List ℕ) (k : ℕ → Bool) :
    press B (e :: es) l X k = press B es (l+1) (fold X (B*2^l) e) k := rfl

theorem press_eq {B n : ℕ} {z : ℕ → ℕ} (hz : ∀ i, 4 * z i < 2^B) (z0 : ∀ i, n ≤ i → z i = 0)
    (m l : ℕ) (k : ℕ → Bool) :
    press B ((List.range' (l+1) m).map fun l => enc B n (sieve B (even l))) l
      (enc B n (gapped z l)) k = k (enc B n (gapped z (l+m))) := by
  have g0 (l i : ℕ) (hi : n ≤ i) : gapped z l i = 0 := by
    obtain ⟨g,e,h,he,hh,rfl⟩ := split_at l i
    rw [gapped_at z he hh]
    split
    · rename_i c
      subst c
      have a : 2^l*(2*g+0)+h ≤ 2*(g*2^l+h) := by
        rw [show 2^l*(2*g+0) = 2*(g*2^l) by ring]; omega
      rw [pairs, z0 _ (by omega), z0 _ (by omega)]
    · rfl
  have gb (l i : ℕ) : 2 * gapped z l i < 2^B := by
    unfold gapped
    split
    · unfold pairs
      have a := hz (2*(i / 2^(l+1) * 2^l + i % 2^l))
      have b := hz (2*(i / 2^(l+1) * 2^l + i % 2^l)+1)
      omega
    · exact Nat.pow_pos (by decide)
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, List.map_cons]
    have e := fold_eq (s := 2^l) (even (l+1)) (gb l) (g0 l)
    simp only [gapped_succ] at e
    rw [press_cons, e, ih (l+1), show l+1+m = l+(m+1) by ring]

/-- Sum neighbouring digits t times. -/
noncomputable def gather (B e : ℕ) (es : List ℕ) (t : ℕ) : ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun X k => k X) (fun _ ih X k =>
    press B es 0 (fold X B e) fun X => ih X k) t

theorem gather_succ (B e t X : ℕ) (es : List ℕ) (k : ℕ → Bool) :
    gather B e es (t+1) X k = press B es 0 (fold X B e) fun X => gather B e es t X k := rfl

theorem gather_eq {B L : ℕ} (t : ℕ) {z : ℕ → ℕ} (hz : ∀ i, 2^(t+1) * z i < 2^B)
    (z0 : ∀ i, 2^(L+1) ≤ i → z i = 0) (k : ℕ → Bool) :
    gather B (enc B (2^(L+1)) (sieve B (even 0)))
      ((List.range' 1 L).map fun l => enc B (2^(L+1)) (sieve B (even l))) t
      (enc B (2^(L+1)) z) k = k (enc B (2^(L+1)) (pairs^[t] z)) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    have four (i : ℕ) : 4 * z i < 2^B := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hz i)
      exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ t+1+1 by omega)
    have e := fold_eq (B := B) (n := 2^(L+1)) (s := 1) (even 0) (fun i => by have := four i; omega) z0
    simp only [gapped_zero, Nat.mul_one] at e
    rw [gather_succ, e, press_eq four z0 L 0, Nat.zero_add, enc_congr fun i hi => gapped_last z0 hi,
      Function.iterate_succ_apply]
    apply ih
    · intro i
      have a := hz (2*i)
      have b := hz (2*i+1)
      rw [pow_succ] at a b
      unfold pairs
      rw [Nat.mul_add]
      have a' : 2 * (2^(t+1) * z (2*i)) < 2^B := by rwa [← mul_assoc, Nat.mul_comm 2]
      have b' : 2 * (2^(t+1) * z (2*i+1)) < 2^B := by rwa [← mul_assoc, Nat.mul_comm 2]
      omega
    · intro i hi
      rw [pairs, z0 _ (by omega), z0 _ (by omega)]

/-- Build a packed number by halves. -/
noncomputable def gen (B : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun o => f o) (fun k ih o =>
    Nat.add (ih o) (Nat.mul (2^(Nat.mul B (2^k))) (ih (Nat.add o (2^k))))) k

theorem gen_eq (B : ℕ) (f : ℕ → ℕ) (k o : ℕ) : gen B f k o = enc B (2^k) fun i => f (o+i) := by
  induction k generalizing o with
  | zero => simp [gen, enc]
  | succ k ih =>
    change gen B f k o + 2^(B*2^k) * gen B f k (o+2^k) = _
    rw [ih, ih, pow_succ, Nat.mul_two, enc_add]
    simp only [Nat.add_assoc]

theorem gen_zero (B : ℕ) (f : ℕ → ℕ) (k : ℕ) : gen B f k 0 = enc B (2^k) f := by
  rw [gen_eq]; simp only [Nat.zero_add]

theorem enc_repeat (B K m : ℕ) (x : ℕ → ℕ) :
    enc B K x * enc (B*K) m (fun _ => 1) = enc B (m*K) fun i => x (i % K) := by
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    rw [enc_add, Nat.mul_add, ih, Nat.succ_mul, enc_add]
    congr 1
    rw [show enc (B*K) 1 (fun _ => 1) = 1 by simp [enc], Nat.mul_one, Nat.mul_comm,
      show B*K*m = B*(m*K) by ring]
    congr 1
    exact enc_congr fun i hi => by rw [Nat.mul_comm m, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-- Constants for a matrix with 2^k vertices and 2^q letters; k+q = L+1. -/
noncomputable def setup (B q k L : ℕ) (ok : ℕ → Bool) (f : ℕ → ℕ → ℕ → List ℕ → Bool) : Bool :=
  forceN (gen (B*2^k) (fun _ => 1) q 0) fun R => forceN (gen B (sieve B ok) (L+1) 0) fun o =>
    forceN (gen B (sieve B (even 0)) (L+1) 0) fun e =>
      forceL ((List.range' 1 L).map fun l => gen B (sieve B (even l)) (L+1) 0) fun es => f R o e es

noncomputable def advance (B q R o e : ℕ) (es : List ℕ) (X : ℕ) (c : ℕ → Bool) : Bool :=
  gather B e es q (Nat.land (Nat.mul X R) o) c

theorem advance_eq {B q k L : ℕ} (hL : k+q = L+1) {ok : ℕ → Bool} {x : ℕ → ℕ}
    (hx : ∀ i, 2^(q+1) * x i < 2^B) (c : ℕ → Bool) :
    advance B q (enc (B*2^k) (2^q) fun _ => 1) (enc B (2^(L+1)) (sieve B ok))
      (enc B (2^(L+1)) (sieve B (even 0)))
      ((List.range' 1 L).map fun l => enc B (2^(L+1)) (sieve B (even l))) (enc B (2^k) x) c =
      c (enc B (2^k) (mul (2^q) (2^k) ok x)) := by
  have hn : 2^(L+1) = 2^q*2^k := by rw [← hL, pow_add, Nat.mul_comm]
  have bound (i : ℕ) : x i < 2^B :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (hx i)
  change gather B _ _ q ((enc B (2^k) x * _) &&& _) c = _
  rw [enc_repeat, ← hn, enc_sieve _ ok fun i => bound _,
    enc_congr (x := fun i => if ok i then x (i % 2^k) else 0)
      (y := fun i => if i < 2^(L+1) then if ok i then x (i % 2^k) else 0 else 0)
      fun i hi => by rw [ite_eq_left hi]]
  rw [gather_eq]
  · congr 1
    have v (u a : ℕ) (ha : a < 2^q) : 2^q*u+a < 2^(L+1) ↔ u < 2^k := by
      rw [hn]
      constructor
      · intro h; exact Nat.lt_of_mul_lt_mul_left (a := 2^q) (by omega)
      · intro h
        have : 2^q*(u+1) ≤ 2^q*2^k := Nat.mul_le_mul_left _ h
        rw [Nat.mul_add] at this
        omega
    rw [enc_extend (m := 2^k)]
    · apply enc_congr
      intro u hu
      rw [pairs_iter, mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [ite_eq_left ((v u a (mem_range.mp ha)).mpr hu)]
    · rw [hn]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    · intro u hu
      rw [pairs_iter]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [ite_eq_right fun t => by have := (v u a (mem_range.mp ha)).mp t; omega]
  · intro i
    split
    · split
      · exact hx _
      · exact Nat.pow_pos (by decide)
    · exact Nat.pow_pos (by decide)
  · intro i hi
    exact ite_eq_right (by omega)

/-- Test P at iterates n to n+m. The map t acts after each step. -/
noncomputable def drive (t : ℕ → ℕ) (P : ℕ → ℕ → Bool) (B q R o e : ℕ) (es : List ℕ) (m : ℕ) :
    ℕ → ℕ → Bool :=
  Nat.rec (fun n X => P n X) (fun _ ih n X => Bool.rec false
    (advance B q R o e es X fun X => forceN (t X) fun X => ih (Nat.succ n) X) (P n X)) m

noncomputable def run (t : ℕ → ℕ) (P : ℕ → ℕ → Bool) (B q k L : ℕ) (ok : ℕ → Bool) (m X : ℕ) : Bool :=
  Nat.beq (Nat.add k q) (Nat.succ L) && setup B q k L ok fun R o e es =>
    forceN X fun X => drive t P B q R o e es m 0 X

theorem run_spec {t : ℕ → ℕ} {P : ℕ → ℕ → Bool} {B q k L m X : ℕ} {ok : ℕ → Bool}
    {F : ℕ → ℕ → ℕ} (h : run t P B q k L ok m X = true) (start : X = enc B (2^k) (F 0))
    (small : ∀ n < m, ∀ i, 2^(q+1) * F n i < 2^B)
    (next : ∀ n, t (enc B (2^k) (mul (2^q) (2^k) ok (F n))) = enc B (2^k) (F (n+1))) :
    ∀ n ≤ m, P n (enc B (2^k) (F n)) = true := by
  rw [run, Bool.and_eq_true_iff] at h
  obtain ⟨hL,h⟩ := h
  have hL : k+q = L+1 := Nat.eq_of_beq_eq_true hL
  simp only [setup, forceN_eq, forceL_eq, gen_zero] at h
  rw [start] at h
  have main (m n : ℕ) (small : ∀ i < m, ∀ j, 2^(q+1) * F (n+i) j < 2^B)
      (h : drive t P B q (enc (B*2^k) (2^q) fun _ => 1) (enc B (2^(L+1)) (sieve B ok))
        (enc B (2^(L+1)) (sieve B (even 0)))
        ((List.range' 1 L).map fun l => enc B (2^(L+1)) (sieve B (even l))) m n
        (enc B (2^k) (F n)) = true) : ∀ i ≤ m, P (n+i) (enc B (2^k) (F (n+i))) = true := by
    induction m generalizing n with
    | zero => intro i hi; obtain rfl : i = 0 := by omega
              exact h
    | succ m ih =>
      change Bool.rec (motive := fun _ => Bool) false
        (advance _ _ _ _ _ _ _ fun X => forceN (t X) fun X => drive t P _ _ _ _ _ _ m (n+1) X)
        (P n _) = true at h
      rw [advance_eq hL (fun j => by simpa using small 0 (by omega) j), forceN_eq, next] at h
      cases hP : P n (enc B (2^k) (F n)) with
      | false => rw [hP] at h; exact absurd h (by simp)
      | true =>
        rw [hP] at h
        intro i hi
        cases i with
        | zero => exact hP
        | succ i =>
          have := ih (n+1) (fun i hi j => by
            have := small (i+1) (by omega) j
            rwa [show n+(i+1) = n+1+i by ring] at this) h i (by omega)
          rwa [show n+1+i = n+(i+1) by ring] at this
  intro n hn
  have := main m 0 (fun i hi j => by rw [Nat.zero_add]; exact small i hi j) h n hn
  rwa [Nat.zero_add] at this

theorem iter_bound {q K b : ℕ} {ok : ℕ → Bool} {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 2^b) (n i : ℕ) :
    (mul (2^q) K ok)^[n] f i ≤ 2^(q*n+b) := by
  induction n generalizing i with
  | zero => simpa using hf i
  | succ n ih =>
    rw [Function.iterate_succ_apply', mul]
    calc _ ≤ ∑ _a ∈ range (2^q), 2^(q*n+b) := Finset.sum_le_sum fun a _ => by
          split
          · exact ih _
          · exact Nat.zero_le _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add]; congr 1; ring

theorem enc_and_lt {B n : ℕ} {x y : ℕ → ℕ} (hx : ∀ i < n, x i < 2^B) (hy : ∀ i < n, y i < 2^B) :
    enc B n x &&& enc B n y = enc B n fun i => x i &&& y i := by
  have p := Nat.pow_pos (n := B) (show 0 < 2 by decide)
  have cut (z : ℕ → ℕ) : enc B n z = enc B n fun i => if i < n then z i else 0 :=
    enc_congr fun i hi => by rw [ite_eq_left hi]
  rw [cut x, cut y, enc_and]
  · exact enc_congr fun i hi => by rw [ite_eq_left hi, ite_eq_left hi]
  · intro i; split
    · exact hx i (by assumption)
    · exact p
  · intro i; split
    · exact hy i (by assumption)
    · exact p

theorem low2_enc (A K b j : ℕ) (ok : ℕ → Bool) (n u : ℕ) :
    low2 A K b j ok n u = enc b K fun v => (mul A K ok)^[n] (unit v) u % 2^j := rfl

theorem low2_next {q Q j : ℕ} (hQ : 0 < Q) {ok : ℕ → Bool} (n : ℕ) {u : ℕ} (hu : u < 2^q*Q) :
    mul (2^q) (2^q*Q) ok (low2 (2^q) (2^q*Q) (q+j) j ok n) u &&& blocks (2^q*Q) (q+j) j =
      low2 (2^q) (2^q*Q) (q+j) j ok (n+1) u := by
  have t := congrArg (·.getD u 0) (trim_step (q := q) (ok := ok) (j := j) hQ n)
  rw [step_eq _ _ hQ, trim, tab, List.map_map] at t
  change (tab (2^q*Q) fun u => mul (2^q) (2^q*Q) ok _ u &&& blocks (2^q*Q) (q+j) j).getD u 0 =
    (tab _ _).getD u 0 at t
  rwa [tab_get _ _ _ hu, tab_get _ _ _ hu] at t

theorem low2_small (q j K : ℕ) (ok : ℕ → Bool) (n u : ℕ) :
    2^(q+1) * low2 (2^q) K (q+j) j ok n u < 2^((q+j)*K+1) := by
  have t : 2^q * low2 (2^q) K (q+j) j ok n u < 2^((q+j)*K) := by
    rw [low2_enc, enc_scale]
    apply enc_lt
    intro v
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
  rw [pow_succ, pow_succ, Nat.mul_right_comm]
  omega

theorem mul_small {q K B : ℕ} {ok : ℕ → Bool} {x : ℕ → ℕ} (h : ∀ i, 2^(q+1) * x i < 2^B) (u : ℕ) :
    mul (2^q) K ok x u < 2^B := by
  have p := Nat.pow_pos (n := B) (show 0 < 2 by decide)
  have le : 2 * mul (2^q) K ok x u ≤ 2^B := by
    unfold mul
    rw [Finset.mul_sum]
    have t : ∀ a ∈ range (2^q), 2^q * (2 * if ok (2^q*u+a) then x ((2^q*u+a) % K) else 0) ≤ 2^B := by
      intro a _
      split
      · have := h ((2^q*u+a) % K)
        rw [pow_succ, mul_assoc] at this
        exact this.le
      · simp
    have s := Finset.sum_le_sum t
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at s
    exact Nat.le_of_mul_le_mul_left s (Nat.pow_pos (by decide))
  omega

/-- The trace modulo 2^j, read off a packed matrix by one mask and one division. -/
theorem trace_read {q j K : ℕ} (ok : ℕ → Bool) (n : ℕ) :
    (enc ((q+j)*K+1) K (low2 (2^q) K (q+j) j ok n) &&&
      enc ((q+j)*K+1) K fun u => 2^((q+j)*u) * (2^j-1)) % (2^((q+j)*K+1+(q+j))-1) % 2^j =
      trace (2^q) K ok n % 2^j := by
  have pj := Nat.pow_pos (n := j) (show 0 < 2 by decide)
  have jb : 2^j ≤ 2^(q+j) := Nat.pow_le_pow_right (by decide) (by omega)
  have small (u : ℕ) : low2 (2^q) K (q+j) j ok n u < 2^((q+j)*K+1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (low2_small q j K ok n u)
  have single (u : ℕ) (hu : u < K) (c : ℕ → ℕ) :
      enc (q+j) K (fun v => if v = u then c v else 0) = 2^((q+j)*u) * c u := by
    rw [enc, Finset.sum_eq_single_of_mem u (mem_range.mpr hu), ite_eq_left rfl]
    intro v _ h; rw [ite_eq_right h, Nat.mul_zero]
  have each (u : ℕ) (hu : u < K) : low2 (2^q) K (q+j) j ok n u &&& 2^((q+j)*u) * (2^j-1) =
      2^((q+j)*u) * ((mul (2^q) K ok)^[n] (unit u) u % 2^j) := by
    rw [← single u hu fun _ => 2^j-1, low2_enc, enc_and,
      ← single u hu fun v => (mul (2^q) K ok)^[n] (unit v) u % 2^j]
    · apply enc_congr
      intro v _
      split
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      · exact Nat.and_zero _
    · exact fun v => (Nat.mod_lt _ pj).trans_le jb
    · intro v; split <;> omega
  have dsmall (u : ℕ) (hu : u < K) : 2^((q+j)*u) * (2^j-1) < 2^((q+j)*K+1) := by
    rw [← single u hu fun _ => 2^j-1]
    refine (enc_lt K fun v => ?_).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    split <;> omega
  rw [enc_and_lt (fun u _ => small u) dsmall, enc_congr each]
  have e : enc ((q+j)*K+1) K (fun u => 2^((q+j)*u) * ((mul (2^q) K ok)^[n] (unit u) u % 2^j)) =
      enc ((q+j)*K+1+(q+j)) K fun u => (mul (2^q) K ok)^[n] (unit u) u % 2^j := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_assoc, ← pow_add, ← Nat.add_mul]
  rw [e, enc_cast, trace, ← Finset.sum_nat_mod]
  have a : ∑ u ∈ range K, (mul (2^q) K ok)^[n] (unit u) u % 2^j ≤
      enc (q+j) K fun u => (mul (2^q) K ok)^[n] (unit u) u % 2^j :=
    Finset.sum_le_sum fun u _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have b := enc_lt (B := q+j) K (x := fun u => (mul (2^q) K ok)^[n] (unit u) u % 2^j)
    fun u => (Nat.mod_lt _ pj).trans_le jb
  have c : 2^((q+j)*K+1) ≤ 2^((q+j)*K+1+(q+j)) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at c
  have := Nat.pow_pos (n := (q+j)*K) (show 0 < 2 by decide)
  omega

end LeanGCT.Walk

namespace LeanGCT.Classification
open Twins Finset Walk

theorem Kind.pow (c : Kind) : c.size = 2^(c.rows*c.len) := (pow_mul _ _ _).symm

theorem Kind.trace_eq (c : Kind) (r n : ℕ) :
    c.tr r n = trace (2^c.rows) (2^(c.rows*c.len)) (c.test r) n := by
  rw [← c.pow]

/-- The traces modulo 2^j at widths 0 to M are the listed numbers. -/
noncomputable def tableOK (c : Kind) (r j M : ℕ) (T : List ℕ) : Bool :=
  let k := c.rows*c.len
  let b := c.rows+j
  let B := b*2^k+1
  Nat.ble 1 c.len && Nat.ble 1 j && forceN (blocks (2^k) b j) fun l =>
    forceN (gen B (fun _ => l) k 0) fun t =>
    forceN (gen B (fun u => 2^(b*u) * (2^j-1)) k 0) fun d =>
      run (fun X => Nat.land X t)
        (fun n X => Nat.beq (Nat.mod (Nat.mod (Nat.land X d) (2^(B+b)-1)) (2^j)) (T.getD n 0))
        B c.rows k (k+c.rows-1) (c.test r) M (gen B (fun u => 2^(b*u)) k 0)

theorem table_spec {c : Kind} {r j M : ℕ} {T : List ℕ} (h : tableOK c r j M T = true) :
    ∀ n ≤ M, c.tr r n % 2^j = T.getD n 0 := by
  simp only [tableOK, Bool.and_eq_true_iff, forceN_eq, gen_zero] at h
  obtain ⟨⟨hl,hj⟩,h⟩ := h
  have hj : 0 < j := Nat.le_of_ble_eq_true hj
  have sp : 2^c.rows * c.groups = 2^(c.rows*c.len) := by
    rw [← c.pow, c.split (Nat.le_of_ble_eq_true hl)]
  intro n hn
  rw [c.trace_eq, ← trace_read]
  refine Nat.eq_of_beq_eq_true (run_spec h
    (F := low2 (2^c.rows) (2^(c.rows*c.len)) (c.rows+j) j (c.test r)) ?_ ?_ ?_ n hn)
  · apply enc_congr
    intro u hu
    have t := congrArg (·.getD u 0) (low_start (A := 2^c.rows) (K := 2^(c.rows*c.len))
      (b := c.rows+j) (ok := c.test r) hj)
    rwa [start, tab_get _ _ _ hu, tab_get _ _ _ hu] at t
  · exact fun n _ u => low2_small _ _ _ _ n u
  · intro n
    rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl]
    have next (u : ℕ) (hu : u < 2^(c.rows*c.len)) := low2_next (q := c.rows) (j := j)
      c.groups_pos (ok := c.test r) n (by rw [sp]; exact hu)
    rw [sp] at next
    rw [enc_and_lt (fun u _ => mul_small (fun i => low2_small _ _ _ _ n i) u), enc_congr next]
    intro u _
    have t : blocks (2^(c.rows*c.len)) (c.rows+j) j = enc (c.rows+j) (2^(c.rows*c.len))
        fun _ => 2^j-1 := tab_sum _ _
    rw [t]
    refine (enc_lt _ fun _ => ?_).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have := Nat.pow_pos (n := j) (show 0 < 2 by decide)
    have : 2^j ≤ 2^(c.rows+j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem not_blt (M i : ℕ) : Nat.blt (M+i) M = false := by
  rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega

theorem run_iter {c : Kind} {r s M : ℕ} {P : ℕ → ℕ → Bool} {f : ℕ → ℕ} {X : ℕ}
    (hM : 0 < M) (hf : ∀ u, f u ≤ 2^s) (start : X = enc (c.rows*M+s+2) (2^(c.rows*c.len)) f)
    (h : run (fun X => X) P (c.rows*M+s+2) c.rows (c.rows*c.len) (c.rows*c.len+c.rows-1)
      (c.test r) (M-1) X = true) {n : ℕ} (hn : n < M) :
    P n (enc (c.rows*M+s+2) (2^(c.rows*c.len))
      ((mul (2^c.rows) (2^(c.rows*c.len)) (c.test r))^[n] f)) = true ∧
    ∀ u, (mul (2^c.rows) (2^(c.rows*c.len)) (c.test r))^[n] f u < 2^(c.rows*M+s+2) := by
  constructor
  · refine run_spec h (F := fun n => (mul (2^c.rows) (2^(c.rows*c.len)) (c.test r))^[n] f)
      start ?_ ?_ n (by omega)
    · intro n hn u
      have b := iter_bound (q := c.rows) (K := 2^(c.rows*c.len)) (ok := c.test r) hf n u
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ b) ?_
      rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      have : c.rows*(n+1) ≤ c.rows*M := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this
      omega
    · intro n
      exact congrArg _ (Function.iterate_succ_apply' _ n f).symm
  · intro u
    refine lt_of_le_of_lt (iter_bound hf n u) (Nat.pow_lt_pow_right (by decide) ?_)
    have : c.rows*n ≤ c.rows*M := Nat.mul_le_mul_left _ hn.le
    omega

/-- Lower bounds X at widths M to M+C-1, repeating with factor g. -/
noncomputable def lowOK (c : Kind) (r v g M C : ℕ) (X : List ℕ) : Bool :=
  let k := c.rows*c.len
  let B := c.rows*(M+C)+0+2
  Nat.blt v (2^k) && Nat.ble 1 M && run (fun X => X) (fun n V =>
    (!Nat.beq n C || Nat.ble g (digit B v V)) &&
      (Nat.blt n M || Nat.ble (X.getD (n-M) 0) (digit B v V)))
    B c.rows k (k+c.rows-1) (c.test r) (M+C-1) (gen B (fun u => Bool.rec 0 1 (Nat.beq u v)) k 0)

theorem low_spec {c : Kind} {r v g M C : ℕ} {X : List ℕ} (h : lowOK c r v g M C X = true) :
    ∀ i < C, ∀ j, g^j * X.getD i 0 ≤ c.tr r (M+i+C*j) := by
  simp only [lowOK, Bool.and_eq_true_iff, gen_zero] at h
  obtain ⟨⟨hv,hM⟩,h⟩ := h
  have hv : v < 2^(c.rows*c.len) := Nat.le_of_ble_eq_true hv
  have hM : 0 < M := Nat.le_of_ble_eq_true hM
  intro i hi j
  have P (n : ℕ) (hn : n < M+C) := run_iter (s := 0) (f := unit v) (by omega)
    (fun u => by unfold unit; split <;> simp)
    (enc_congr fun u _ => by
      unfold unit
      by_cases e : u = v
      · rw [beq_of e, ite_eq_left e]
      · rw [ite_eq_right e, show Nat.beq u v = false from
          Bool.eq_false_iff.mpr fun t => e (Nat.eq_of_beq_eq_true t)]) h hn
  have a := (P C (by omega)).1
  have b := (P (M+i) (by omega)).1
  rw [enc_digit (P C (by omega)).2 hv, Bool.and_eq_true_iff, Nat.beq_refl, Bool.not_true,
    Bool.false_or] at a
  rw [enc_digit (P (M+i) (by omega)).2 hv, Bool.and_eq_true_iff, not_blt, Bool.false_or,
    Nat.add_sub_cancel_left] at b
  rw [c.trace_eq]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_ble_eq_true b.2)).trans
    (Walk.low (Nat.pow_pos (by decide)) hv (Nat.le_of_ble_eq_true a.1) (M+i) j)

/-- Strict upper bounds X at widths of parity q from M to M+C-1, repeating with factor g.
The weights are the digits of W, s bits each. -/
noncomputable def highOK (c : Kind) (r s W q g M C : ℕ) (X : List ℕ) : Bool :=
  let k := c.rows*c.len
  let B := c.rows*(M+C)+s+2
  Nat.ble 1 M && ((List.range (2^k)).all fun u => Nat.ble 1 (digit s u W)) &&
    run (fun X => X) (fun n V =>
      (!Nat.beq n C || (List.range (2^k)).all fun u => Nat.ble (digit B u V) (g * digit s u W)) &&
      (Nat.blt n M || !Nat.beq (n % 2) q || Nat.blt
        (tab (2^k) fun u => (digit B u V + digit s u W - 1) / digit s u W).sum (X.getD (n-M) 0)))
      B c.rows k (k+c.rows-1) (c.test r) (M+C-1) (gen B (fun u => digit s u W) k 0)

theorem high_spec {c : Kind} {r s W q g M C : ℕ} {X : List ℕ} (hg : 0 < g)
    (h : highOK c r s W q g M C X = true) :
    ∀ i < C, (M+i) % 2 = q → ∀ j, c.tr r (M+i+C*j) < g^j * X.getD i 0 := by
  simp only [highOK, Bool.and_eq_true_iff, gen_zero] at h
  obtain ⟨⟨hM,hw⟩,h⟩ := h
  have hM : 0 < M := Nat.le_of_ble_eq_true hM
  have pos (u : ℕ) (hu : u < 2^(c.rows*c.len)) : 0 < digit s u W :=
    Nat.le_of_ble_eq_true (List.all_eq_true.mp hw u (List.mem_range.mpr hu))
  intro i hi hq j
  have P (n : ℕ) (hn : n < M+C) := run_iter (s := s) (f := fun u => digit s u W) (by omega)
    (fun u => (Nat.mod_lt _ (Nat.pow_pos (by decide))).le) rfl h hn
  have a := (P C (by omega)).1
  have b := (P (M+i) (by omega)).1
  rw [Bool.and_eq_true_iff, Nat.beq_refl, Bool.not_true, Bool.false_or] at a
  rw [Bool.and_eq_true_iff, not_blt, hq, Nat.beq_refl, Bool.not_true, Bool.false_or,
    Bool.false_or, Nat.add_sub_cancel_left, tab_sum] at b
  have a' (u : ℕ) (hu : u < 2^(c.rows*c.len)) := Nat.le_of_ble_eq_true
    (List.all_eq_true.mp a.1 u (List.mem_range.mpr hu))
  rw [c.trace_eq]
  refine lt_of_le_of_lt (Walk.high (Nat.pow_pos (by decide)) pos (g := g) (C := C)
    (fun u hu => ?_) (M+i) j (fun u hu => ?_))
    (Nat.mul_lt_mul_of_pos_left (Nat.le_of_ble_eq_true b.2) (Nat.pow_pos hg))
  · have := a' u hu
    rwa [enc_digit (P C (by omega)).2 hu] at this
  · rw [enc_digit (P (M+i) (by omega)).2 hu]
    have p := pos u hu
    generalize (mul _ _ _)^[M+i] _ u = f
    have x := Nat.div_add_mod (f + digit s u W - 1) (digit s u W)
    have y := Nat.mod_lt (f + digit s u W - 1) p
    omega

/-- Lists that differ at positions of parity q from N to M. -/
def differ (N M q : ℕ) (T U : List ℕ) : Bool :=
  (List.range (M+1)).all fun n => Nat.blt n N || !Nat.beq (n % 2) q ||
    !Nat.beq (T.getD n 0) (U.getD n 0)

/-- Count d separates rules a and b from N to M, and growth of count c does so from M on. -/
theorem far_of {N M C q a b j g : ℕ} {c d : Kind} {T U X : List ℕ} (hN : 0 < N)
    (hC : 0 < C) (two : C % 2 = 0)
    (ta : ∀ n ≤ M, d.tr a n % 2^j = T.getD n 0) (tb : ∀ n ≤ M, d.tr b n % 2^j = U.getD n 0)
    (ne : differ N M q T U = true)
    (lo : ∀ i < C, ∀ j, g^j * X.getD i 0 ≤ c.tr a (M+i+C*j))
    (hi : ∀ i < C, (M+i) % 2 = q → ∀ j, c.tr b (M+i+C*j) < g^j * X.getD i 0) : Far N a b q := by
  intro n hn hq
  rcases Nat.lt_or_ge M n with lt | le
  · apply trace_separates c (by omega)
    obtain ⟨i,h,k,rfl⟩ := position hC lt.le
    have p : (M+i) % 2 = q := by rw [← hq, Nat.add_mod (M+i), Nat.mul_mod, two]; simp
    exact ((hi i h p k).trans_le (lo i h k)).ne'
  · apply trace_separates d (by omega)
    intro e
    have t := List.all_eq_true.mp ne n (List.mem_range.mpr (by omega))
    rw [← ta n le, ← tb n le, e, Nat.beq_refl, hq, Nat.beq_refl, show Nat.blt n N = false by
      rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega] at t
    exact absurd t (by simp)

end LeanGCT.Classification
