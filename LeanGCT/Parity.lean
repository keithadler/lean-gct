module
public import LeanGCT.Threshold

/-! Any complete selection of positive widths must include both parities. -/
@[expose] public section
namespace LeanGCT.Classification.Small
open Twins

theorem both_parities (ns : List ℕ) (pos : ∀ n ∈ ns, 0 < n) (h : Sufficient ns) :
    (∃ n ∈ ns, Odd n) ∧ (∃ n ∈ ns, Even n) := by
  constructor
  · by_contra miss
    apply (by decide +kernel : rep 15 ≠ rep 240)
    apply (classification (by decide) (by decide)).mp
    apply h _ _ (by decide) (by decide)
    intro n hn
    have : NeZero n := ⟨(pos n hn).ne'⟩
    exact even_shift (Nat.not_odd_iff_even.mp fun ho => miss ⟨n,hn,ho⟩)
  · by_contra miss
    apply (by decide +kernel : rep 24 ≠ rep 46)
    apply (classification (by decide) (by decide)).mp
    apply h _ _ (by decide) (by decide)
    intro n hn
    have : NeZero n := ⟨(pos n hn).ne'⟩
    exact wolfram_24_46.mpr (Nat.not_even_iff_odd.mp fun he => miss ⟨n,hn,he⟩)

end LeanGCT.Classification.Small
