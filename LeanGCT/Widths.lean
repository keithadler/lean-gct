module
public import LeanGCT.Widths.Block0
public import LeanGCT.Widths.Block1
public import LeanGCT.Widths.Block2
public import LeanGCT.Widths.Block3
public import LeanGCT.Widths.Block4
public import LeanGCT.Widths.Block5
public import LeanGCT.Widths.Block6
public import LeanGCT.Widths.Block7

/-! Exactly which sets of ring sizes classify the elementary rules. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins Widths

theorem entries_length : entries.length = 88 := by
  have := congrArg List.length entries_names
  rw [List.length_map] at this
  exact this.trans (by decide +kernel)

theorem entries_apart (p q : ℕ) (hp : p < q) (hq : q < entries.length) :
    pairOK extra.far extra.one 24 12 entries[p] entries[q] = true := by
  have l := entries_length
  rcases Nat.lt_or_ge p 6 with h | h
  · exact block_spec block0 (by omega) (by omega) hp hq
  rcases Nat.lt_or_ge p 13 with h | h
  · exact block_spec block1 (by omega) (by omega) hp hq
  rcases Nat.lt_or_ge p 20 with h | h
  · exact block_spec block2 (by omega) (by omega) hp hq
  rcases Nat.lt_or_ge p 28 with h | h
  · exact block_spec block3 (by omega) (by omega) hp hq
  rcases Nat.lt_or_ge p 38 with h | h
  · exact block_spec block4 (by omega) (by omega) hp hq
  rcases Nat.lt_or_ge p 50 with h | h
  · exact block_spec block5 (by omega) (by omega) hp hq
  rcases Nat.lt_or_ge p 66 with h | h
  · exact block_spec block6 (by omega) (by omega) hp hq
  · exact block_spec block7 (by omega) (by omega) hp hq

/-- One odd and one even width decide uniform conjugacy, apart from {1,2}, {2,3} and {1,4}. -/
theorem odd_even {o e : ℕ} (h : Permitted o e) {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    Uniform a b ↔ Conjugate (wolfram (n:=o) a) (wolfram b) ∧
      Conjugate (wolfram (n:=e) a) (wolfram b) := by
  have po : 0 < o := h.1.pos
  refine ⟨fun u => ⟨u o po, u e h.2.2.1⟩, fun u => ?_⟩
  exact permitted_complete extra (by decide) (by decide) entries_good entries_names entries_apart
    h ha hb u.1 u.2

/-- Theorem 6. A set of positive widths is complete exactly when it contains an odd width a
and an even width b with {a,b} not one of {1,2}, {2,3}, {1,4}. -/
theorem complete_widths (S : Set ℕ) (pos : ∀ n ∈ S, 0 < n) :
    (∀ r s : ℕ, r < 256 → s < 256 →
      (∀ n ∈ S, Conjugate (wolfram (n:=n) r) (wolfram s)) → Uniform r s) ↔
    ∃ a ∈ S, ∃ b ∈ S, Odd a ∧ Even b ∧
      ({a, b} : Set ℕ) ∉ ({{1, 2}, {2, 3}, {1, 4}} : Set (Set ℕ)) := by
  have key {a b : ℕ} (ha : Odd a) (hb : Even b) (pb : 0 < b) :
      Permitted a b ↔ ({a, b} : Set ℕ) ∉ ({{1, 2}, {2, 3}, {1, 4}} : Set (Set ℕ)) := by
    have ha' := Nat.odd_iff.mp ha
    have hb' := Nat.even_iff.mp hb
    simp only [Permitted, Set.mem_insert_iff, Set.mem_singleton_iff, Set.pair_eq_pair_iff]
    constructor
    · rintro ⟨_,_,_,_,_,_⟩; omega
    · intro h; exact ⟨ha,hb,pb,by omega,by omega,by omega⟩
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,p⟩ := Complete.permitted pos h
    exact ⟨a,ha,b,hb,p.1,p.2.1,(key p.1 p.2.1 p.2.2.1).mp p⟩
  · rintro ⟨a,ha,b,hb,oa,eb,ne⟩ r s hr hs h
    exact (odd_even ((key oa eb (pos b hb)).mpr ne) hr hs).mpr ⟨h a ha, h b hb⟩

end LeanGCT.Classification
