module
public import LeanGCT.SpectraCount

/-! Three pairs of rules on five cells, compared by listing all 32 rows. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
open Twins Function

def returnsTo {n : ℕ} (c : Row n → ℕ) (f : Row n → Row n) (j k : ℕ) : ℕ :=
  (rows n).countP fun x => c (f^[j] x) == c (f^[k] x)

theorem returnsTo_eq {n : ℕ} {c : Row n → ℕ} (h : Enumeration n c) {f g : Row n → Row n}
    (q : Conjugate f g) (j k : ℕ) : returnsTo c f j k = returnsTo c g j k := by
  obtain ⟨e,he⟩ := q
  have it (i : ℕ) (x : Row n) : g^[i] (e x) = e (f^[i] x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply, iterate_succ_apply, ← he, ih]
  have eq (x y : Row n) : (c (e x) == c (e y)) = (c x == c y) := by simp [h.inj.eq_iff]
  unfold returnsTo
  rw [← (h.perm e).countP_eq (fun x => c (g^[j] x) == c (g^[k] x)), List.countP_map]
  simp only [Function.comp_def, it, eq]

theorem five {a b : ℕ} (j k : ℕ) (h : returnsTo Spectra.code5 (wolfram a) j k ≠
    returnsTo Spectra.code5 (wolfram b) j k) : ¬Small.iso 5 a b :=
  fun q => h (returnsTo_eq Spectra.enum5 q j k)

theorem one35_41_5 : ¬Small.iso 5 35 41 := five 5 0 (by decide +kernel)
theorem one41_43_5 : ¬Small.iso 5 41 43 := five 5 0 (by decide +kernel)
/-- Fifteen rows have equal first and sixth images under Rule 35, and ten under Rule 43. -/
theorem one35_43_5 : ¬Small.iso 5 35 43 := five 6 1 (by decide +kernel)

end LeanGCT.Classification.Widths
