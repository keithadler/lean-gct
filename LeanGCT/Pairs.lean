module
public import LeanGCT.Machine
public import LeanGCT.Parity

/-! From certificates for the 88 representatives to all pairs of widths. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins

/-- All data for one rule. The four labels are its invariants at widths 1 to 4. -/
structure Entry where
  r : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  s4 : ℕ
  recs : List Rec

noncomputable def Entry.check (N C : ℕ) (e : Entry) : Bool :=
  Nat.beq e.s1 (Small.stat1 e.r) && Nat.beq e.s2 (Small.stat2 e.r) &&
  Nat.beq e.s3 (Small.stat3 e.r) && Nat.beq e.s4 (Small.stat4 e.r) &&
  e.recs.all fun x => Nat.beq x.r e.r && x.check N C

structure Entry.Good (N C : ℕ) (e : Entry) : Prop where
  h1 : e.s1 = Small.stat1 e.r
  h2 : e.s2 = Small.stat2 e.r
  h3 : e.s3 = Small.stat3 e.r
  h4 : e.s4 = Small.stat4 e.r
  recs : ∀ x ∈ e.recs, x.r = e.r ∧ x.Good N C

theorem Entry.good {N C : ℕ} {e : Entry} (h : e.check N C = true) : e.Good N C := by
  simp only [Entry.check, Bool.and_eq_true_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,r⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c,
    Nat.eq_of_beq_eq_true d, fun x hx => ⟨Nat.eq_of_beq_eq_true (r x hx).1, Rec.good (r x hx).2⟩⟩

def both (a b : Entry) (p : Rec → Rec → Bool) : Bool :=
  a.recs.any fun x => b.recs.any fun y => decide (x.c = y.c) && p x y

theorem both_spec {a b : Entry} {p : Rec → Rec → Bool} (h : both a b p = true) :
    ∃ x ∈ a.recs, ∃ y ∈ b.recs, x.c = y.c ∧ p x y = true := by
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨x,hx,y,hy,h.1,h.2⟩

def listed (s : List (ℕ × ℕ × ℕ)) (a b q : ℕ) : Bool :=
  s.any fun t => Nat.beq t.1 a && Nat.beq t.2.1 b && Nat.beq t.2.2 q

theorem listed_spec {s : List (ℕ × ℕ × ℕ)} {a b q : ℕ} (h : listed s a b q = true) :
    (a,b,q) ∈ s := by
  obtain ⟨⟨x,y,z⟩,ht,p⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true_iff] at p
  obtain ⟨⟨h1,h2⟩,h3⟩ := p
  cases Nat.eq_of_beq_eq_true h1
  cases Nat.eq_of_beq_eq_true h2
  cases Nat.eq_of_beq_eq_true h3
  exact ht

/-- Pairs (a,b,q) with their own certificate for all widths of parity q from N on, and
pairs (a,b,n) with their own certificate at the single width n. -/
structure Extra (N : ℕ) where
  far : List (ℕ × ℕ × ℕ)
  one : List (ℕ × ℕ × ℕ)
  hfar : ∀ t ∈ far, Far N t.1 t.2.1 t.2.2
  hone : ∀ t ∈ one, ¬Small.iso t.2.2 t.1 t.2.1

def near (one : List (ℕ × ℕ × ℕ)) (N q : ℕ) (a b : Entry) : Bool :=
  (List.range N).all fun n => Nat.blt n 5 || !Nat.beq (n % 2) q ||
    (both a b (fun x y => !Nat.beq (x.T.getD n 0) (y.T.getD n 0)) || listed one a.r b.r n)

def far (N C q : ℕ) (a b : Entry) : Bool :=
  both a b fun x y => grow N C q x y || grow N C q y x || residue N C q x y

/-- Certified to differ at every width of parity q from five on. -/
def apart (s one : List (ℕ × ℕ × ℕ)) (N C q : ℕ) (a b : Entry) : Bool :=
  near one N q a b && (far N C q a b || listed s a.r b.r q)

theorem apart_spec {N C q : ℕ} (s : Extra N) (hC : 0 < C) (two : C % 2 = 0) {a b : Entry} (ha : a.Good N C) (hb : b.Good N C)
    (h : apart s.far s.one N C q a b = true) : Far 5 a.r b.r q := by
  rw [apart, Bool.and_eq_true_iff] at h
  intro n hn hq
  rcases Nat.lt_or_ge n N with lt | ge
  · have t := List.all_eq_true.mp h.1 n (List.mem_range.mpr lt)
    rw [hq, Nat.beq_refl, show Nat.blt n 5 = false by
      rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega] at t
    rw [Bool.not_true, Bool.false_or, Bool.false_or] at t
    rcases Bool.or_eq_true_iff.mp t with t | t
    rotate_left
    · exact s.hone _ (listed_spec t)
    obtain ⟨x,hx,y,hy,c,p⟩ := both_spec t
    obtain ⟨rx,gx⟩ := ha.recs x hx
    obtain ⟨ry,gy⟩ := hb.recs y hy
    apply trace_separates x.c (by omega)
    rw [← rx, gx.table n (by omega)]
    rw [c, ← ry, gy.table n (by omega)]
    intro e
    rw [beq_of e] at p
    exact absurd p (by simp)
  · rcases Bool.or_eq_true_iff.mp h.2 with f | f
    · obtain ⟨x,hx,y,hy,c,p⟩ := both_spec f
      obtain ⟨rx,gx⟩ := ha.recs x hx
      obtain ⟨ry,gy⟩ := hb.recs y hy
      apply trace_separates x.c (by omega)
      rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff] at p
      have goal : x.c.tr x.r n ≠ y.c.tr y.r n := by
        rcases p with (p | p) | p
        · exact (grow_spec hC two gx gy p ge hq).ne'
        · exact (grow_spec hC two gy gx p ge hq).ne
        · exact residue_spec hC two gx gy p ge hq
      rw [rx, ry, ← c] at goal
      exact goal
    · exact s.hfar _ (listed_spec f) n ge hq

/-- Every permitted pair of widths tells these two rules apart. -/
def pairOK (s one : List (ℕ × ℕ × ℕ)) (N C : ℕ) (a b : Entry) : Bool :=
  let d1 := !Nat.beq a.s1 b.s1
  let d2 := !Nat.beq a.s2 b.s2
  let d3 := !Nat.beq a.s3 b.s3
  let d4 := !Nat.beq a.s4 b.s4
  bif apart s one N C 0 a b then (d3 || d4) && ((d2 && d4) || apart s one N C 1 a b)
  else d1 && d3 && apart s one N C 1 a b

def Permitted (o e : ℕ) : Prop :=
  Odd o ∧ Even e ∧ 0 < e ∧ ¬(o = 1 ∧ e = 2) ∧ ¬(o = 3 ∧ e = 2) ∧ ¬(o = 1 ∧ e = 4)

theorem pairOK_spec {N C : ℕ} (s : Extra N) (hC : 0 < C) (two : C % 2 = 0) {a b : Entry} (ha : a.Good N C) (hb : b.Good N C)
    (h : pairOK s.far s.one N C a b = true) {o e : ℕ} (p : Permitted o e) :
    ¬(Small.iso o a.r b.r ∧ Small.iso e a.r b.r) := by
  rintro ⟨io,ie⟩
  obtain ⟨odd,even,pos,n12,n32,n14⟩ := p
  have odd := Nat.odd_iff.mp odd
  have even := Nat.even_iff.mp even
  have E (t : apart s.far s.one N C 0 a b = true) : e < 5 := by
    by_contra c
    exact apart_spec s hC two ha hb t e (by omega) even ie
  have O (t : apart s.far s.one N C 1 a b = true) : o < 5 := by
    by_contra c
    exact apart_spec s hC two ha hb t o (by omega) odd io
  have D1 (t : (!Nat.beq a.s1 b.s1) = true) : o ≠ 1 := by
    rintro rfl
    rw [beq_of (by rw [ha.h1, hb.h1]; exact Small.inv1 io)] at t
    exact absurd t (by simp)
  have D2 (t : (!Nat.beq a.s2 b.s2) = true) : e ≠ 2 := by
    rintro rfl
    rw [beq_of (by rw [ha.h2, hb.h2]; exact Small.inv2 ie)] at t
    exact absurd t (by simp)
  have D3 (t : (!Nat.beq a.s3 b.s3) = true) : o ≠ 3 := by
    rintro rfl
    rw [beq_of (by rw [ha.h3, hb.h3]; exact Small.inv3 io)] at t
    exact absurd t (by simp)
  have D4 (t : (!Nat.beq a.s4 b.s4) = true) : e ≠ 4 := by
    rintro rfl
    rw [beq_of (by rw [ha.h4, hb.h4]; exact Small.inv4 ie)] at t
    exact absurd t (by simp)
  unfold pairOK at h
  cases hE : apart s.far s.one N C 0 a b with
  | true =>
    have := E hE
    simp only [hE, Bool.cond_true, Bool.and_eq_true_iff, Bool.or_eq_true_iff] at h
    obtain ⟨x,y⟩ := h
    rcases y with ⟨y,z⟩ | y
    · have := D2 y; have := D4 z; omega
    · have := O y
      rcases x with x | x
      · have := D3 x; omega
      · have := D4 x; omega
  | false =>
    simp only [hE, Bool.cond_false, Bool.and_eq_true_iff] at h
    have := D1 h.1.1; have := D3 h.1.2; have := O h.2
    omega

/-- Compare the entries from position i to i+k-1 with all later ones. -/
def block (s one : List (ℕ × ℕ × ℕ)) (N C : ℕ) (l : List Entry) (i k : ℕ) : Bool :=
  (List.range k).all fun j => match l.drop (i+j) with
    | [] => true
    | a :: t => t.all (pairOK s one N C a)

theorem block_spec {s one : List (ℕ × ℕ × ℕ)} {N C i k p q : ℕ} {l : List Entry}
    (h : block s one N C l i k = true) (hi : i ≤ p) (hk : p < i+k) (hpq : p < q) (hq : q < l.length) :
    pairOK s one N C l[p] l[q] = true := by
  have t := List.all_eq_true.mp h (p-i) (List.mem_range.mpr (by omega))
  rw [show i+(p-i) = p by omega, List.drop_eq_getElem_cons (by omega)] at t
  apply List.all_eq_true.mp t
  rw [List.mem_iff_getElem]
  refine ⟨q-(p+1), by simp; omega, ?_⟩
  simp only [List.getElem_drop]
  congr 1
  omega

theorem permitted_complete {N C : ℕ} (s : Extra N) (hC : 0 < C) (two : C % 2 = 0) {l : List Entry} (hl : ∀ a ∈ l, a.Good N C)
    (names : l.map Entry.r = species)
    (ok : ∀ p q, (hp : p < q) → (hq : q < l.length) → pairOK s.far s.one N C l[p] l[q] = true)
    {o e : ℕ} (per : Permitted o e) {r t : ℕ} (hr : r < 256) (ht : t < 256)
    (io : Small.iso o r t) (ie : Small.iso e r t) : Uniform r t := by
  have po : 0 < o := Nat.pos_of_ne_zero fun h => by
    have := per.1; rw [h] at this; exact absurd this (by decide)
  have pe : 0 < e := per.2.2.1
  apply (classification hr ht).mpr
  by_contra ne
  have find (x : ℕ) (hx : x ∈ species) : ∃ i, ∃ h : i < l.length, l[i].r = x := by
    rw [← names, List.mem_iff_getElem] at hx
    obtain ⟨i,h,e⟩ := hx
    exact ⟨i, by simpa using h, by simpa using e⟩
  have move {n : ℕ} (hn : 0 < n) (h : Small.iso n r t) : Small.iso n (rep r) (rep t) :=
    (Small.transfer (symm_uniform (certificate hr).2 n hn) (symm_uniform (certificate ht).2 n hn)).mp h
  have flip {n x y : ℕ} (h : Small.iso n x y) : Small.iso n y x :=
    Small.via (c:=y) ⟨Equiv.refl _,fun _ => rfl⟩ h
  have jo := move po io
  have je := move pe ie
  obtain ⟨i,hi,ei⟩ := find _ (certificate hr).1
  obtain ⟨j,hj,ej⟩ := find _ (certificate ht).1
  rw [← ei, ← ej] at jo je ne
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact pairOK_spec s hC two (hl _ (List.getElem_mem hi)) (hl _ (List.getElem_mem hj))
      (ok i j h hj) per ⟨jo,je⟩
  · subst h; exact ne rfl
  · exact pairOK_spec s hC two (hl _ (List.getElem_mem hj)) (hl _ (List.getElem_mem hi))
      (ok j i h hi) per ⟨flip jo, flip je⟩

/-! Necessity, for arbitrary sets of widths. -/

/-- Conjugacy at every width in the set forces conjugacy at every positive width. -/
def Complete (S : Set ℕ) : Prop :=
  ∀ a b : ℕ, a < 256 → b < 256 → (∀ n ∈ S, Small.iso n a b) → Uniform a b

theorem Complete.parities {S : Set ℕ} (h : Complete S) : (∃ n ∈ S, Odd n) ∧ ∃ n ∈ S, Even n := by
  constructor
  · by_contra miss
    apply (by decide +kernel : rep 15 ≠ rep 240)
    apply (classification (by decide) (by decide)).mp
    exact h _ _ (by decide) (by decide) fun n hn =>
      even_shift (Nat.not_odd_iff_even.mp fun ho => miss ⟨n,hn,ho⟩)
  · by_contra miss
    apply (by decide +kernel : rep 24 ≠ rep 46)
    apply (classification (by decide) (by decide)).mp
    refine h _ _ (by decide) (by decide) fun n hn => ?_
    have ho : Odd n := Nat.not_even_iff_odd.mp fun he => miss ⟨n,hn,he⟩
    have : NeZero n := ⟨fun z => by rw [z] at ho; exact absurd ho (by decide)⟩
    exact wolfram_24_46.mpr ho

theorem Complete.small {S : Set ℕ} (h : Complete S) (pos : ∀ n ∈ S, 0 < n)
    (le : ∀ n ∈ S, n ≤ 4) : 3 ∈ S ∧ 4 ∈ S := by
  classical
  have t := (Small.threshold ((List.range 5).filter (· ∈ S)) (by
    intro n hn
    have := (List.mem_filter.mp hn)
    have m : n ∈ S := by simpa using this.2
    exact ⟨pos n m, le n m⟩)).mp (by
      intro a b ha hb j
      refine h a b ha hb fun n hn => j n ?_
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by have := le n hn; omega, hn⟩)
  simpa using t

theorem Complete.permitted {S : Set ℕ} (pos : ∀ n ∈ S, 0 < n) (h : Complete S) :
    ∃ o ∈ S, ∃ e ∈ S, Permitted o e := by
  obtain ⟨⟨o,ho,oo⟩,⟨e,he,ee⟩⟩ := h.parities
  have pe := pos e he
  by_cases big : ∃ n ∈ S, 4 < n
  · obtain ⟨n,hn,gt⟩ := big
    rcases Nat.even_or_odd n with p | p
    · exact ⟨o,ho,n,hn,oo,p,by omega,by omega,by omega,by omega⟩
    · exact ⟨n,hn,e,he,p,ee,pe,by omega,by omega,by omega⟩
  · obtain ⟨a,b⟩ := h.small pos fun n hn => by
      by_contra c
      exact big ⟨n,hn,by omega⟩
    exact ⟨3,a,4,b,by decide,by decide,by omega,by omega,by omega,by omega⟩

end LeanGCT.Classification
