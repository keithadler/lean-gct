module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-! State-graph conjugacy of elementary cellular automata 24 and 46. -/
@[expose] public section
namespace LeanGCT.Twins
open Finset
abbrev Row (n : ℕ) := ZMod n → Bool
variable {n : ℕ}

def delta (x : Row n) : Row n := fun i => x (i-1) ^^ x i
def ends (x : Row n) : Row n := fun i => x i && !x (i+1)
def pair (x : Row n) : Row n := fun i => x i || x (i-1)
def rev (x : Row n) : Row n := fun i => x (-i)
def f (x : Row n) := ends (delta x)
def g (x : Row n) := pair (ends x)

-- The second rule is written in reflected coordinates.
def rule24 (x : Row n) : Row n := fun i =>
  (x (i-1) ^^ x i) && (x i == x (i+1))
def rule46 (x : Row n) : Row n := fun i =>
  ((!x (i-1)) && x i) || ((!x i) && x (i+1))

/-- Wolfram numbering, with the left bit most significant. -/
def wolfram (r : ℕ) (x : Row n) : Row n := fun i =>
  r.testBit (4 * (x (i-1)).toNat + 2 * (x i).toNat + (x (i+1)).toNat)

theorem codes (x : Row n) : rule24 x = wolfram 24 x ∧ rule46 x = wolfram 46 x := by
  constructor <;> funext i <;> simp only [rule24, rule46, wolfram] <;>
    cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl

theorem local24 (x : Row n) : rule24 x = f x := by
  funext i
  simp only [rule24, f, ends, delta, add_sub_cancel_right]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl

theorem local46 (x : Row n) : rule46 (rev x) = rev (g x) := by
  funext i
  simp only [rule46, rev, g, pair, ends, sub_add_cancel,
    show -(i-1) = -i+1 by ring, show -(i+1) = -i-1 by ring]
  cases x (-i) <;> cases x (-i+1) <;> cases x (-i-1) <;> rfl

def Sparse (s : Row n) := ∀ i, s i = true → s (i+1) = false

theorem isolated (x : Row n) : Sparse (ends x) := by
  intro i
  simp [ends]
  aesop

theorem intertwine (s : Row n) (hs : Sparse s) : ends (pair s) = f s := by
  funext i
  have a := hs (i-1)
  rw [sub_add_cancel] at a
  have b := hs i
  simp only [ends, pair, f, delta, add_sub_cancel_right]
  revert a b
  cases s (i-1) <;> cases s i <;> cases s (i+1) <;> decide

variable [NeZero n]

omit [NeZero n] in
theorem noAlternation (hn : Odd n) (s : Row n)
    (ha : ∀ i, s (i+1) = !s i) : False := by
  have step (k : ℕ) : s (↑(2*k : ℕ)) = s 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.cast_add_one, Nat.cast_add_one, ha, ha]
      simpa using ih
  obtain ⟨k,hk⟩ := hn
  have e := ZMod.natCast_self n
  conv_lhs at e => arg 1; rw [hk]
  rw [Nat.cast_add_one] at e
  have q := ha (↑(2*k : ℕ))
  rw [e, step] at q
  cases h : s 0 <;> simp [h] at q

theorem pairInj (hn : Odd n) {s t : Row n} (hs : Sparse s) (ht : Sparse t)
    (he : pair s = pair t) : s = t := by
  have jump (i : ZMod n) (h : s i ≠ t i) :
      s (i+1) ≠ t (i+1) ∧ s (i+1) = !s i := by
    have a := hs i
    have b := ht i
    have c := congrFun he (i+1)
    simp only [pair, add_sub_cancel_right] at c
    revert a b c h
    cases s i <;> cases t i <;> cases s (i+1) <;> cases t (i+1) <;> decide
  funext j
  by_contra hj
  apply noAlternation hn s
  intro i
  apply (jump i _).2
  suffices ∀ k : ℕ, s (j+k) ≠ t (j+k) by
    simpa using this (i-j).val
  intro k
  induction k with
  | zero => simpa
  | succ k ih => rw [Nat.cast_add_one, ← add_assoc]; exact (jump _ ih).1


-- Cut the cycle at j. The bit at j and all the other differences
-- determine the original row uniquely.
def cut (j : ZMod n) (x : Row n) : Row n :=
  fun i => if i = j then x i else delta x i

theorem cutInj (j : ZMod n) : Function.Injective (cut j) := by
  intro x y h
  funext i
  suffices ∀ k : ℕ, x (j+k) = y (j+k) by simpa using this (i-j).val
  intro k
  induction k with
  | zero => simpa [cut] using congrFun h j
  | succ k ih =>
    rw [Nat.cast_add_one, ← add_assoc]
    have e := congrFun h (j+k+1)
    by_cases q : j+k+1 = j
    · simpa only [cut, ite_eq_left q] using e
    · simpa only [cut, ite_eq_right q, delta, add_sub_cancel_right, ih, Bool.xor_right_inj] using e

def hits (p : Finset (ZMod n)) (s : Row n) : Prop := ∀ i ∈ p, s i = true
open scoped Classical in
theorem hitsCount (hn : Odd n) (p : Finset (ZMod n)) :
    #{x : Row n | hits p (f x)} = #{x : Row n | hits p (ends x)} := by
  by_cases h : ∃ j, j ∉ p ∧ j-1 ∉ p
  · obtain ⟨j,hj,hprev⟩ := h
    let e := Equiv.ofBijective (cut j) ⟨cutInj j, Finite.injective_iff_surjective.mp (cutInj j)⟩
    apply card_equiv e
    intro x
    rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, hits]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have a : i ≠ j := by rintro rfl; contradiction
    have b : i+1 ≠ j := by rintro rfl; simp [hi] at hprev
    change ends (delta x) i = true ↔ ends (cut j x) i = true
    simp [ends, cut, a, b]
  · have impossible (x : Row n) (hx : hits p (ends x)) : False := by
      apply noAlternation hn x
      intro i
      by_cases hi : i ∈ p
      · have a := hx i hi
        simp [ends] at a
        simp [a]
      · have hi' : i+1 ∈ p := by
          by_contra q
          exact h ⟨i+1,q,by simpa⟩
        have hp : i-1 ∈ p := by by_contra q; exact h ⟨i,hi,q⟩
        have a := hx (i+1) hi'
        have b := hx (i-1) hp
        simp [ends] at a b
        simp [a,b]
    simp [f, show ∀ x : Row n, ¬hits p (ends x) from impossible]

-- Inclusion-exclusion by splitting off one forbidden position at a time.
open scoped Classical
noncomputable def count (a : Row n → Row n) (p q : Finset (ZMod n)) :=
  #{x | hits p (a x) ∧ ∀ i ∈ q, a x i ≠ true}

theorem splitCount (a : Row n → Row n) (p q : Finset (ZMod n)) (i : ZMod n) :
    count a (insert i p) q + count a p (insert i q) = count a p q := by
  unfold count
  rw [← card_filter_add_card_filter_not (s := {x | hits p (a x) ∧ ∀ j ∈ q, a x j ≠ true})
    (fun x => a x i = true)]
  congr 2 <;> ext x <;> simp [hits] <;> tauto

theorem counts (hn : Odd n) (p q : Finset (ZMod n)) :
    count f p q = count ends p q := by
  induction q using Finset.induction_on generalizing p with
  | empty => simpa [count] using hitsCount hn p
  | @insert i q _ ih =>
    have h := splitCount (f (n:=n)) p q i
    rw [ih, ih] at h
    exact Nat.add_left_cancel (h.trans (splitCount ends p q i).symm)

theorem fibers (hn : Odd n) (s : Row n) :
    #{x | f x = s} = #{x | ends x = s} := by
  have test (y : Row n) :
      (hits {i | s i = true} y ∧ ∀ i ∈ ({i | s i = false} : Finset _), y i ≠ true) ↔ y = s := by
    simp only [hits, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a,b⟩
      funext i
      cases h : s i with
      | true => exact a i h
      | false => simpa using b i h
    · rintro rfl
      simp
  simpa only [count, test] using counts hn {i | s i = true} {i | s i = false}


def Paired (y : Row n) := ∃ x, Sparse x ∧ pair x = y

theorem leafCount (hn : Odd n) (s : Row n) :
    Fintype.card {x : Row n // f x = s ∧ ¬Sparse x} =
    Fintype.card {y : Row n // ends y = s ∧ ¬Paired y} := by
  have z : #{x : Row n | f x = s ∧ Sparse x} =
      #{y : Row n | ends y = s ∧ Paired y} := by
    apply card_bij (fun x _ => pair x)
    · intro x hx
      simp at hx
      rw [mem_filter]; simp [intertwine x hx.2, hx.1, Paired]
      exact ⟨x,hx.2,rfl⟩
    · intro x hx y hy he
      simp at hx hy
      exact pairInj hn hx.2 hy.2 he
    · intro y hy
      rw [mem_filter] at hy; simp [Paired] at hy
      obtain ⟨a,x,b,rfl⟩ := hy
      rw [intertwine x b] at a
      exact ⟨x,by simp [a,b],rfl⟩
  have a := card_filter_add_card_filter_not (s := {x : Row n | f x = s}) Sparse
  have b := card_filter_add_card_filter_not (s := {x : Row n | ends x = s}) Paired
  simp only [filter_filter] at a b
  rw [Fintype.card_subtype, Fintype.card_subtype]
  rw [z, fibers hn] at a
  exact Nat.add_left_cancel (a.trans b.symm)

theorem oddMatch (hn : Odd n) :
    ∃ e : Row n ≃ Row n, ∀ x, e (f x) = g (e x) := by
  let L (s : Row n) := Fintype.equivOfCardEq (leafCount hn s)
  let H (x : Row n) := if h : Sparse x then pair x else (L (f x) ⟨x,rfl,h⟩).val
  have prop (x : Row n) : ends (H x) = f x ∧ (Paired (H x) ↔ Sparse x) := by
    unfold H
    split
    next h => exact ⟨intertwine x h,iff_of_true ⟨x,h,rfl⟩ h⟩
    next h =>
      have a := (L (f x) ⟨x,rfl,h⟩).property
      exact ⟨a.1,iff_of_false a.2 h⟩
  have inj : Function.Injective H := by
    intro x y he
    have eq := (prop x).1.symm.trans ((congrArg ends he).trans (prop y).1)
    have iffxy : Sparse x ↔ Sparse y := by rw [← (prop x).2, ← (prop y).2, he]
    by_cases hx : Sparse x
    · have hy := iffxy.mp hx
      apply pairInj hn hx hy
      simpa [H,hx,hy] using he
    · have hy := mt iffxy.mpr hx
      have aux (s : Row n) (a : f x = s) (b : f y = s) :
          (L s ⟨x,a,hx⟩).val = (L s ⟨y,b,hy⟩).val → x = y :=
        fun h => congrArg Subtype.val ((L s).injective (Subtype.ext h))
      apply aux (f x) rfl eq.symm
      have hh (u : Row n) (hu : ¬Sparse u) (s : Row n) (a : f u = s) :
          H u = (L s ⟨u,a,hu⟩).val := by subst s; simp [H,hu]
      rw [← hh x hx _ rfl, ← hh y hy _ eq.symm, he]
  refine ⟨Equiv.ofBijective H ⟨inj,Finite.injective_iff_surjective.mp inj⟩, ?_⟩
  intro x
  change H (f x) = pair (ends (H x))
  rw [(prop x).1]
  have a : Sparse (f x) := isolated _
  simp [H,a]

def Match (n : ℕ) := ∃ e : Row n ≃ Row n, ∀ x, e (rule24 x) = rule46 (e x)

theorem oddConjugacy (hn : Odd n) : Match n := by
  obtain ⟨e,h⟩ := oddMatch hn
  let r : Row n ≃ Row n := ⟨rev,rev,by intro x; funext i; simp [rev],by intro x; funext i; simp [rev]⟩
  refine ⟨e.trans r, ?_⟩
  intro x
  change rev (e (rule24 x)) = rule46 (rev (e x))
  rw [local24, h, local46]


omit [NeZero n] in
theorem fixed46 (x : Row n) (h : rule46 x = x) : x = fun _ => false := by
  funext i
  cases hi : x i with
  | false => rfl
  | true =>
    have a := congrFun h i
    have b := congrFun h (i-1)
    simp [rule46,hi] at a
    simp [rule46,hi,a] at b

theorem dark46 (x : Row n) (h : rule46 x = fun _ => false) :
    x = fun _ => x 0 := by
  have forward (i : ZMod n) (hi : x i = false) : x (i+1) = false := by
    have a := congrFun h i
    simpa [rule46,hi] using a
  have prop (i j : ZMod n) (hi : x i = false) : x j = false := by
    suffices ∀ k : ℕ, x (i+k) = false by simpa using this (j-i).val
    intro k
    induction k with
    | zero => simpa
    | succ k ih => rw [Nat.cast_add_one, ← add_assoc]; exact forward _ ih
  funext i
  cases a : x i with
  | false => exact (prop i 0 a).symm
  | true =>
    cases b : x 0 with
    | true => rfl
    | false => have := prop 0 i b; simp [a] at this

theorem evenObstruction (hn : Even n) : ¬Match n := by
  rintro ⟨e,h⟩
  let z : Row n := fun _ => false
  let u : Row n := fun _ => true
  let m := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  let a : Row n := fun i => decide (m i = 1)
  have az : a ≠ z := by
    intro eq
    have := congrFun eq 1
    simp [a,z] at this
  have au : a ≠ u := by
    intro eq
    have := congrFun eq 0
    simp [a,u] at this
  have af : rule24 a = z := by
    funext i
    have b (v : ZMod 2) : ((decide (v = 1)) == (decide (v+1 = 1))) = false := by decide +revert
    simp only [rule24, a, z, map_add, map_one, b, Bool.and_false]
  have zf : rule24 z = z := by funext i; rfl
  have uf : rule24 u = z := by funext i; rfl
  have ez : e z = z := fixed46 _ ((h z).symm.trans (congrArg e zf))
  have c (x : Row n) (hx : rule24 x = z) : e x = fun _ => e x 0 :=
    dark46 _ (by rw [← h,hx,ez])
  have neq (x y : Row n) (hx : rule24 x = z) (hy : rule24 y = z) (ne : x ≠ y) :
      e x 0 ≠ e y 0 := by
    intro eq
    exact ne (e.injective ((c x hx).trans ((congrArg (fun b => fun _ : ZMod n => b) eq).trans (c y hy).symm)))
  have p := neq a z af zf az
  have q := neq a u af uf au
  have r := neq u z uf zf (by intro eq; have h0 : true = false := congrFun eq 0; contradiction)
  revert p q r
  cases e a 0 <;> cases e z 0 <;> cases e u 0 <;> decide

/-- Graph isomorphism for the two synchronous rules, for every positive width. -/
theorem match_iff_odd : Match n ↔ Odd n := by
  exact ⟨fun h => Classical.byContradiction fun hn => evenObstruction (Nat.not_odd_iff_even.mp hn) h, oddConjugacy⟩

theorem wolfram_24_46 :
    (∃ e : Row n ≃ Row n, ∀ x, e (wolfram 24 x) = wolfram 46 (e x)) ↔ Odd n := by
  simpa only [Match, (codes _).1, (codes _).2] using (match_iff_odd (n := n))

end LeanGCT.Twins
