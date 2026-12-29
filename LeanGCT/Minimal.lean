module
public import LeanGCT.Classification

/-! A lower bound on how many widths are necessary for uniform classification. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins

theorem even_shift {n : ℕ} (hn : Even n) :
    Conjugate (wolfram (n:=n) 15) (wolfram 240) := by
  let r := ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2)
  let b : Row n := fun i => decide (r i = 1)
  have alt (i : ZMod n) : b (i-1) = !b i := by
    have t : ∀ v : ZMod 2, decide (v-1 = 1) = !decide (v = 1) := by decide
    simp only [b,map_sub,map_one,t]
  have a (x : Row n) (i : ZMod n) : wolfram 15 x i = !x (i-1) := by
    unfold wolfram
    cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl
  have c (x : Row n) (i : ZMod n) : wolfram 240 x i = x (i-1) := by
    unfold wolfram
    cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl
  refine ⟨translate b,fun x => ?_⟩
  funext i
  change (b i ^^ wolfram 15 x i) = wolfram 240 (Twins.flip b x) i
  rw [a,c,Twins.flip,alt]
  cases b i <;> cases x (i-1) <;> rfl

/-- Every single positive width merges some distinct uniform classes. -/
theorem one_width_never_suffices (n : ℕ) [NeZero n] :
    ∃ a b : ℕ, a < 256 ∧ b < 256 ∧
      Conjugate (wolfram (n:=n) a) (wolfram b) ∧ ¬Uniform a b := by
  by_cases hn : Odd n
  · refine ⟨24,46,by decide,by decide,wolfram_24_46.mpr hn,?_⟩
    intro h
    exact (by decide +kernel : rep 24 ≠ rep 46)
      ((classification (by decide) (by decide)).mp h)
  · refine ⟨15,240,by decide,by decide,even_shift (Nat.not_odd_iff_even.mp hn),?_⟩
    intro h
    exact (by decide +kernel : rep 15 ≠ rep 240)
      ((classification (by decide) (by decide)).mp h)

end LeanGCT.Classification
