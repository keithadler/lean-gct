module
public import LeanGCT.Spectrum
public import LeanGCT.Minimal

/-! Koopman spectra at all widths separate exactly 77 families of elementary rules. -/
@[expose] public section
namespace LeanGCT.Classification.Spectra
open Twins Spectrum Function

variable {n : ℕ} [NeZero n]

abbrev Loops (n : ℕ) [NeZero n] (r s : ℕ) : Prop :=
  ∀ k, returns (wolfram (n:=n) r) k = returns (wolfram (n:=n) s) k

omit [NeZero n] in
theorem at_ (r : ℕ) (x : Row n) (i : ZMod n) :
    wolfram r x i = gate r (x (i-1)) (x i) (x (i+1)) := rfl

omit [NeZero n] in
theorem at_rev (r : ℕ) (x : Row n) (i : ZMod n) :
    wolfram r (rev x) i = gate r (x (-i+1)) (x (-i)) (x (-i-1)) := by
  rw [at_]
  simp only [rev, show -(i-1) = -i+1 by ring, show -(i+1) = -i-1 by ring]

theorem both {r s : ℕ}
    (a : ∀ k, 0 < k → returns (wolfram (n:=n) r) k ≤ returns (wolfram (n:=n) s) k)
    (b : ∀ k, 0 < k → returns (wolfram (n:=n) s) k ≤ returns (wolfram (n:=n) r) k) :
    Loops n r s := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [returns]
  · exact Nat.le_antisymm (a k h) (b k h)

theorem of_conjugate {r s : ℕ} (h : Conjugate (wolfram (n:=n) r) (wolfram s)) : Loops n r s := by
  obtain ⟨e,he⟩ := h
  refine both (fun k hk => ?_) (fun k hk => ?_)
  · exact returns_le e (fun y => wolfram r (e.symm y)) (fun x _ => he x)
      (fun x _ => by simp) hk
  · refine returns_le e.symm (fun y => wolfram s (e y)) (fun x _ => ?_) (fun x _ => by simp) hk
    apply e.injective
    simp [he]

omit [NeZero n] in
theorem previous {F : Row n → Row n} {x : Row n} (hx : x ∈ periodicPts F) :
    ∃ y ∈ periodicPts F, F y = x := (bijOn_periodicPts (f := F)).surjOn hx

/-! The number of ones, and rules that never create ones. -/
def weight (x : Row n) : ℕ := (Finset.univ.filter fun i => x i = true).card

theorem weight_shift (x : Row n) (c : ZMod n) : weight (fun i => x (i+c)) = weight x := by
  apply Finset.card_bij (fun i _ => i+c)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact add_right_cancel h
  · intro j hj; exact ⟨j-c, by simpa using hj, by simp⟩

theorem weight_le {x y : Row n} (h : ∀ i, y i = true → x i = true) : weight y ≤ weight x :=
  Finset.card_le_card fun i hi => by simpa using h i (by simpa using hi)

theorem tight {x y : Row n} (h : ∀ i, y i = true → x i = true) (e : weight y = weight x) :
    ∀ i, y i = x i := by
  have s := Finset.eq_of_subset_of_card_le
    (s := Finset.univ.filter fun i => y i = true) (t := Finset.univ.filter fun i => x i = true)
    (fun i hi => by simpa using h i (by simpa using hi)) e.ge
  intro i
  have t := congrArg (i ∈ ·) s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at t
  exact Bool.eq_iff_iff.mpr t

/-- An implication from each cell to a fixed neighbour closes up around the ring. -/
theorem spin (z : Row n) (c : ZMod n) (h : ∀ i, z i = true → z (i+c) = true) :
    ∀ i, z i = z (i+c) := tight h (weight_shift z c).symm

theorem settle {F : Row n → Row n} (c : ZMod n)
    (h : ∀ x ∈ periodicPts F, ∀ i, F x i = true → x (i+c) = true)
    {x : Row n} (hx : x ∈ periodicPts F) : ∀ i, F x i = x (i+c) := by
  apply tight (x := fun i => x (i+c)) (h x hx)
  rw [weight_shift]
  exact constant weight (fun y hy => (weight_le (h y hy)).trans (weight_shift y c).le) hx

theorem fixed_of {r : ℕ} (t : ∀ a b c : Bool, gate r a b c = true → b = true)
    {x : Row n} (hx : x ∈ periodicPts (wolfram (n:=n) r)) (i : ZMod n) :
    gate r (x (i-1)) (x i) (x (i+1)) = x i := by
  have h := settle 0 (fun y _ j hj => by simpa using t _ _ _ hj) hx i
  simpa only [add_zero, at_] using h

theorem moves_of {r : ℕ} (t : ∀ a b c : Bool, gate r a b c = true → c = true)
    {x : Row n} (hx : x ∈ periodicPts (wolfram (n:=n) r)) (i : ZMod n) :
    gate r (x (i-1)) (x i) (x (i+1)) = x (i+1) :=
  settle 1 (fun _ _ _ hj => t _ _ _ hj) hx i

/-- Both rules fix every recurrent row. -/
theorem still {r s : ℕ}
    (hr : ∀ x ∈ periodicPts (wolfram (n:=n) r), wolfram r x = x)
    (h : ∀ x ∈ periodicPts (wolfram (n:=n) r), wolfram s x = x) {k : ℕ} (hk : 0 < k) :
    returns (wolfram (n:=n) r) k ≤ returns (wolfram (n:=n) s) k :=
  returns_le id (wolfram r) (fun x hx => by simp [hr x hx, h x hx]) (fun _ _ => rfl) hk

omit [NeZero n] in
theorem rev_rev (x : Row n) : rev (rev x) = x := by funext i; simp [rev]

/-- Reflection carries the loops of one rule into those of another. -/
theorem mirrored {r s : ℕ}
    (h : ∀ x ∈ periodicPts (wolfram (n:=n) r), rev (wolfram r x) = wolfram s (rev x))
    {k : ℕ} (hk : 0 < k) : returns (wolfram (n:=n) r) k ≤ returns (wolfram (n:=n) s) k :=
  returns_le rev (fun y => wolfram r (rev y)) h (fun x _ => by simp only [rev_rev]) hk

/-! The ten families. -/
theorem p0_8 : Loops n 0 8 := by
  have z (x : Row n) : wolfram 0 x = fun _ => false := by funext i; simp [wolfram]
  have e : wolfram (n:=n) 8 (fun _ => false) = fun _ => false := by
    funext i; simp only [at_]; decide
  have e8 (x : Row n) : wolfram 8 (wolfram 8 x) = fun _ => false := by
    funext i
    have t : ∀ a b c d e : Bool, gate 8 (gate 8 a b c) (gate 8 b c d) (gate 8 c d e) = false := by
      decide
    simp only [at_, sub_add_cancel, add_sub_cancel_right]
    exact t _ _ _ _ _
  refine both (fun k hk => still ?_ ?_ hk) (fun k hk => still ?_ ?_ hk) <;> intro x hx <;>
    obtain ⟨y,hy,rfl⟩ := previous hx
  · rw [z y, z]
  · rw [z y, e]
  · obtain ⟨w,_,rfl⟩ := previous hy
    rw [e8]
    exact (e8 w).symm
  · obtain ⟨w,_,rfl⟩ := previous hy
    rw [e8, z]

def blank (x : Row n) : Row n := fun i => !(x i || x (i+1))
def edge (x : Row n) : Row n := fun i => x i ^^ x (i+1)

theorem p1_19 : Loops n 1 19 := by
  have a : wolfram (n:=n) 1 = blank ∘ pair := by
    funext x i
    simp only [at_, blank, pair, comp_apply, add_sub_cancel_right]
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  have b : wolfram (n:=n) 19 = pair ∘ blank := by
    funext x i
    simp only [at_, blank, pair, comp_apply, sub_add_cancel]
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  refine both (fun k hk => ?_) (fun k hk => ?_) <;> rw [a,b]
  · exact (swap pair blank hk).le
  · exact (swap pair blank hk).ge

theorem p18_126 : Loops n 18 126 := by
  have a : wolfram (n:=n) 18 = edge ∘ pair := by
    funext x i
    simp only [at_, edge, pair, comp_apply, add_sub_cancel_right]
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  have b : wolfram (n:=n) 126 = pair ∘ edge := by
    funext x i
    simp only [at_, edge, pair, comp_apply, sub_add_cancel]
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  refine both (fun k hk => ?_) (fun k hk => ?_) <;> rw [a,b]
  · exact (swap pair edge hk).le
  · exact (swap pair edge hk).ge

omit [NeZero n] in
theorem w24 (x : Row n) : wolfram 24 x = f x := by rw [← (codes x).1, local24]

omit [NeZero n] in
theorem sparse24 {x : Row n} (hx : x ∈ periodicPts (wolfram (n:=n) 24)) : Sparse x := by
  obtain ⟨y,_,rfl⟩ := previous hx
  rw [w24]
  exact isolated _

theorem p24_46 : Loops n 24 46 := by
  have w46 (x : Row n) : wolfram 46 (rev x) = rev (g x) := by rw [← (codes _).2, local46]
  refine both (fun k hk => ?_) (fun k hk => ?_)
  · refine returns_le (fun x => rev (pair x)) (fun y => ends (rev y)) (fun x hx => ?_)
      (fun x hx => ?_) hk
    · simp only [w46, w24, ← intertwine x (sparse24 hx), g]
    · simp only [rev_rev, w24, intertwine x (sparse24 hx)]
  · refine returns_le (fun x => ends (rev x)) (fun y => rev (pair y)) (fun x _ => ?_)
      (fun x _ => ?_) hk
    · have e : wolfram 46 x = rev (g (rev x)) := by rw [← w46, rev_rev]
      simp only [e, rev_rev, w24, g]
      exact intertwine _ (isolated _)
    · have e : wolfram 46 x = rev (g (rev x)) := by rw [← w46, rev_rev]
      rw [e, g]

theorem p2_24 : Loops n 2 24 := by
  refine both (fun k hk => mirrored (fun x hx => ?_) hk) (fun k hk => mirrored (fun x hx => ?_) hk)
  · funext i
    have m := moves_of (r := 2) (by decide) hx
    have h := m (-i)
    have h' := m (-i-1)
    rw [at_rev]
    simp only [rev, at_, sub_add_cancel] at h h' ⊢
    revert h h'
    generalize x (-i-1-1) = a; generalize x (-i-1) = b; generalize x (-i) = c
    generalize x (-i+1) = d
    revert a b c d; decide
  · funext i
    have sp := sparse24 hx
    have m := settle (F := wolfram (n:=n) 24) (-1) (fun y hy j hj => by
      have s := sparse24 hy j
      rw [at_] at hj
      rw [← sub_eq_add_neg]
      revert s hj
      generalize y (j-1) = a; generalize y j = b; generalize y (j+1) = c
      revert a b c; decide) hx
    have h := m (-i)
    have h' := m (-i+1)
    have s := sp (-i-1)
    have s' := sp (-i)
    rw [at_rev]
    simp only [rev, at_, ← sub_eq_add_neg, sub_add_cancel, add_sub_cancel_right] at h h' s s' ⊢
    revert h h' s s'
    generalize x (-i-1) = a; generalize x (-i) = b; generalize x (-i+1) = c
    generalize x (-i+1+1) = d
    revert a b c d; decide

theorem p4_12 : Loops n 4 12 := by
  refine both (fun k hk => still ?_ ?_ hk) (fun k hk => still ?_ ?_ hk) <;> intro x hx <;> funext i
  · exact fixed_of (by decide) hx i
  · have h := fixed_of (r := 4) (by decide) hx i
    rw [at_]; revert h
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  · exact fixed_of (by decide) hx i
  · have m := fixed_of (r := 12) (by decide) hx
    have h := m i
    have h' := m (i+1)
    rw [at_]; simp only [add_sub_cancel_right] at h'; revert h h'
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    generalize x (i+1+1) = d
    revert a b c d; decide

theorem p128_136 : Loops n 128 136 := by
  refine both (fun k hk => still ?_ ?_ hk) (fun k hk => still ?_ ?_ hk) <;> intro x hx <;> funext i
  · exact fixed_of (by decide) hx i
  · have h := fixed_of (r := 128) (by decide) hx i
    rw [at_]; revert h
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  · exact fixed_of (by decide) hx i
  · have m := fixed_of (r := 136) (by decide) hx
    have t : ∀ a b c : Bool, gate 136 a b c = b → b = true → c = true := by decide
    have q := spin x 1 fun j => t _ _ _ (m j)
    have h := q i
    have h' := q (i-1)
    rw [at_]; simp only [sub_add_cancel] at h'; rw [← h, h']
    generalize x i = b
    revert b; decide

theorem p132_140 : Loops n 132 140 := by
  refine both (fun k hk => still ?_ ?_ hk) (fun k hk => still ?_ ?_ hk) <;> intro x hx <;> funext i
  · exact fixed_of (by decide) hx i
  · have h := fixed_of (r := 132) (by decide) hx i
    rw [at_]; revert h
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  · exact fixed_of (by decide) hx i
  · have m := fixed_of (r := 140) (by decide) hx
    have t : ∀ a b c : Bool, gate 140 a b c = b → (a && b) = true → (b && c) = true := by decide
    have q := spin (fun j => x (j-1) && x j) 1 fun j hj => by
      simpa only [add_sub_cancel_right] using t _ _ _ (m j) hj
    have h := q i
    have h' := m i
    simp only [add_sub_cancel_right] at h
    rw [at_]; revert h h'
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide

theorem p130_152 : Loops n 130 152 := by
  refine both (fun k hk => mirrored (fun x hx => ?_) hk) (fun k hk => mirrored (fun x hx => ?_) hk)
  · funext i
    have m := moves_of (r := 130) (by decide) hx
    have t : ∀ a b c : Bool, gate 130 a b c = c → (b && c) = true → (a && b) = true := by decide
    have q := spin (fun j => x j && x (j+1)) (-1) fun j hj => by
      simpa only [← sub_eq_add_neg, sub_add_cancel] using t _ _ _ (m j) hj
    have h := q (-i)
    have h' := m (-i)
    rw [at_rev]
    simp only [rev, at_, ← sub_eq_add_neg, sub_add_cancel] at h h' ⊢
    revert h h'
    generalize x (-i-1) = a; generalize x (-i) = b; generalize x (-i+1) = c
    revert a b c; decide
  · -- Split the output into surviving cells and new cells. Shift the new cells back.
    have split (y : Row n) : weight (wolfram 152 y) =
        weight (fun i => (y i && y (i+1)) || (y i && !y (i+1) && !y (i+1+1))) := by
      let K : Row n := fun i => y i && y (i+1)
      let G : Row n := fun i => y i && !y (i+1) && !y (i+1+1)
      have join (a b : Row n) (d : ∀ i, (a i && b i) = false) :
          weight (fun i => a i || b i) = weight a + weight b := by
        unfold weight
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp
        · rw [Finset.disjoint_filter]
          intro i _ u v
          have := d i
          simp [u,v] at this
      have e : wolfram 152 y = fun i => K i || G (i+(-1)) := by
        funext i
        simp only [K, G, at_, ← sub_eq_add_neg, sub_add_cancel]
        generalize y (i-1) = a; generalize y i = b; generalize y (i+1) = c
        revert a b c; decide
      rw [e, join K (fun i => G (i+(-1))), weight_shift G, ← join K G]
      · intro i
        simp only [K,G]
        generalize y i = a; generalize y (i+1) = b; generalize y (i+1+1) = c
        revert a b c; decide
      · intro i
        simp only [K, G, ← sub_eq_add_neg, sub_add_cancel]
        generalize y (i-1) = a; generalize y i = b; generalize y (i+1) = c
        revert a b c; decide
    have sub (y : Row n) (i : ZMod n) :
        ((y i && y (i+1)) || (y i && !y (i+1) && !y (i+1+1))) = true → y i = true := by
      generalize y i = a; generalize y (i+1) = b; generalize y (i+1+1) = c
      revert a b c; decide
    -- No loop contains the pattern 101.
    have gap (y : Row n) (hy : y ∈ periodicPts (wolfram (n:=n) 152)) (i : ZMod n) :
        (y i && !y (i+1) && y (i+1+1)) = false := by
      have e := constant weight (fun z _ => (split z).le.trans (weight_le (sub z))) hy
      have h := tight (sub y) ((split y).symm.trans e) i
      revert h
      generalize y i = a; generalize y (i+1) = b; generalize y (i+1+1) = c
      revert a b c; decide
    -- Nor 110, since it leads to 101.
    have stop (i : ZMod n) : (x (i-1) && x i) = true → (x i && x (i+1)) = true := by
      have a := gap x hx i
      have b := gap _ ((bijOn_periodicPts (f := wolfram (n:=n) 152)).mapsTo hx) (i-1)
      simp only [at_, sub_add_cancel, add_sub_cancel_right] at a b
      revert a b
      generalize x (i-1-1) = u; generalize x (i-1) = v; generalize x i = a
      generalize x (i+1) = b; generalize x (i+1+1) = c
      revert u v a b c; decide
    have q := spin (fun j => x (j-1) && x j) 1 fun j hj => by
      simpa only [add_sub_cancel_right] using stop j hj
    funext i
    have h := q (-i)
    have h' := gap x hx (-i-1)
    rw [at_rev]
    simp only [rev, at_, sub_add_cancel, add_sub_cancel_right] at h h' ⊢
    revert h h'
    generalize x (-i-1) = a; generalize x (-i) = b; generalize x (-i+1) = c
    revert a b c; decide

def neg (x : Row n) : Row n := fun i => !x i

theorem p162_168 : Loops n 162 168 := by
  have nn (x : Row n) : neg (neg x) = x := by funext i; simp [neg]
  refine both (fun k hk => returns_le neg (fun y => wolfram 162 (neg y)) (fun x hx => ?_)
      (fun x _ => by simp only [nn]) hk)
    (fun k hk => returns_le neg (fun y => wolfram 168 (neg y)) (fun x hx => ?_)
      (fun x _ => by simp only [nn]) hk) <;> funext i
  · have m := moves_of (r := 162) (by decide) hx
    have t : ∀ a b c : Bool, gate 162 a b c = c → (b && c) = true → (a && b) = true := by decide
    have q := spin (fun j => x j && x (j+1)) (-1) fun j hj => by
      simpa only [← sub_eq_add_neg, sub_add_cancel] using t _ _ _ (m j) hj
    have h := q i
    have h' := m i
    simp only [neg, at_, ← sub_eq_add_neg, sub_add_cancel] at h h' ⊢
    revert h h'
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide
  · have m := moves_of (r := 168) (by decide) hx
    have t : ∀ a b c : Bool, gate 168 a b c = c → (!a && !b) = true → (!b && !c) = true := by
      decide
    have q := spin (fun j => !x (j-1) && !x j) 1 fun j hj => by
      simpa only [add_sub_cancel_right] using t _ _ _ (m j) hj
    have h := q i
    have h' := m i
    simp only [neg, at_, add_sub_cancel_right] at h h' ⊢
    revert h h'
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    revert a b c; decide

theorem p36_72 : Loops n 36 72 := by
  have settled (x : Row n) (hx : x ∈ periodicPts (wolfram (n:=n) 36)) : wolfram 36 x = x := by
    obtain ⟨y,hy,rfl⟩ := previous hx
    obtain ⟨z,_,rfl⟩ := previous hy
    funext i
    have t : ∀ a b c d e u v : Bool,
        gate 36 (gate 36 (gate 36 a b c) (gate 36 b c d) (gate 36 c d e))
          (gate 36 (gate 36 b c d) (gate 36 c d e) (gate 36 d e u))
          (gate 36 (gate 36 c d e) (gate 36 d e u) (gate 36 e u v)) =
        gate 36 (gate 36 b c d) (gate 36 c d e) (gate 36 d e u) := by decide
    simp only [at_, sub_add_cancel, add_sub_cancel_right]
    exact t _ _ _ _ _ _ _
  have still72 (x : Row n) (hx : x ∈ periodicPts (wolfram (n:=n) 72)) : wolfram 72 x = x :=
    funext (fixed_of (by decide) hx)
  refine both (fun k hk => returns_le pair (fun y i => y i && y (i+1)) (fun x hx => ?_)
      (fun x hx => ?_) hk)
    (fun k hk => returns_le (fun x i => x i && x (i+1)) pair (fun x hx => ?_)
      (fun x hx => ?_) hk)
  · have m := settled x hx
    rw [m]
    funext i
    have h := congrFun m i
    have h' := congrFun m (i-1)
    simp only [at_, pair, sub_add_cancel, add_sub_cancel_right] at h h' ⊢
    revert h h'
    generalize x (i-1-1) = a; generalize x (i-1) = b; generalize x i = c
    generalize x (i+1) = d
    revert a b c d; decide
  · have m := settled x hx
    rw [m]
    funext i
    have h := congrFun m i
    simp only [at_, pair, add_sub_cancel_right] at h ⊢
    revert h
    generalize x (i-1) = b; generalize x i = c; generalize x (i+1) = d
    revert b c d; decide
  · have m := still72 x hx
    rw [m]
    funext i
    have h := congrFun m i
    have h' := congrFun m (i+1)
    simp only [at_, sub_add_cancel, add_sub_cancel_right] at h h' ⊢
    revert h h'
    generalize x (i-1) = a; generalize x i = b; generalize x (i+1) = c
    generalize x (i+1+1) = d
    revert a b c d; decide
  · have m := still72 x hx
    rw [m]
    funext i
    have h := congrFun m i
    simp only [at_, pair, sub_add_cancel] at h ⊢
    revert h
    generalize x (i-1) = b; generalize x i = c; generalize x (i+1) = d
    revert b c d; decide

end LeanGCT.Classification.Spectra
