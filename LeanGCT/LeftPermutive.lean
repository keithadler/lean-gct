module
public import LeanGCT.LeftEnergy

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- For each observation, its left endpoint is its position minus its time. -/
def endpoint (x : ι → ℤ) (n : ι → ℕ) (i : ι) := x i - (n i : ℤ)

/-- Fill the designated positions, keeping every other site fixed. -/
def fill (p : ι → ℤ) (fixed : ℤ → Bool) (w : ι → Bool) (j : ℤ) :=
  if h : ∃ i, p i = j then w h.choose else fixed j

theorem fill_at {p : ι → ℤ} (hp : Function.Injective p)
    (fixed : ℤ → Bool) (w : ι → Bool) (i : ι) : fill p fixed w (p i) = w i := by
  unfold fill
  split
  · rename_i h
    rw [hp h.choose_spec]
  · exact False.elim (by exact ‹¬ ∃ j, p j = p i› ⟨i,rfl⟩)

def observe (x : ι → ℤ) (n : ι → ℕ) (fixed : ℤ → Bool) (w : ι → Bool) (i : ι) :=
  step30^[n i] (fill (endpoint x n) fixed w) (x i)

/-- The standard triangular bijection for observations with distinct left
endpoints. Compare two assignments at their rightmost differing endpoint. -/
theorem observations_bijective (x : ι → ℤ) (n : ι → ℕ) (fixed : ℤ → Bool)
    (hp : Function.Injective (endpoint x n)) :
    Function.Bijective (observe x n fixed) := by
  apply (Finite.injective_iff_bijective).mp
  intro u v huv
  by_contra h
  let p := endpoint x n
  let s := univ.filter (fun i => u i ≠ v i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_max_image s p hs
  have hd := (mem_filter.mp hi).2
  have hf : fill p fixed v (p i) = !(fill p fixed u (p i)) := by
    rw [fill_at hp, fill_at hp]
    cases hu : u i <;> cases hv : v i <;> simp_all only [ne_eq, not_true_eq_false,
      Bool.not_false, Bool.not_true]
  have hr (j : ℤ) (hj : p i < j) : fill p fixed v j = fill p fixed u j := by
    by_cases hw : ∃ k, p k = j
    · obtain ⟨k, rfl⟩ := hw
      rw [fill_at hp, fill_at hp]
      exact Eq.symm (by_contra fun hn => (not_le.mpr hj)
        (hm k (mem_filter.mpr ⟨mem_univ _, hn⟩)))
    · simp [fill, hw]
  have he : observe x n fixed v i = !(observe x n fixed u i) :=
    step30_left_flip (n i) _ _ (x i) hf hr
  rw [huv] at he
  cases hv : observe x n fixed v i <;> simp [hv] at he

/-- With the center and right half fixed, the center trace at times 1..t
is a permutation of the bits at -1 through -t. -/
theorem center_history_bijective (t : ℕ) (fixed : ℤ → Bool) :
    Function.Bijective (observe (fun _ : Fin t => 0) (fun i => i.val + 1) fixed) := by
  apply observations_bijective
  intro i j h
  simp [endpoint] at h
  exact Fin.ext h

/-- In the four-corner experiment the common leftmost input disappears
from the code, despite permuting each corner separately. -/
theorem outcome_toggle_left (t : ℕ) (ht : 0 < t) (a : Row t) :
    outcome t (toggle t (-(t:ℤ)) a) = outcome t a := by
  have h := funext (row_toggle (p := -(t:ℤ)) (le_refl _) (by omega) a)
  unfold outcome
  rw [h, centerTable_complement t ht]
  exact (code_iff _ _).mpr (Or.inr rfl)


/-- Elementary Rule 240 simply copies the left neighbor. -/
def copyStep (a : ℤ → Bool) (i : ℤ) := a (i-1)

theorem copy_iter (n : ℕ) (a : ℤ → Bool) (i : ℤ) :
    copyStep^[n] a i = a (i-n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', copyStep, ih]
    congr 1
    omega

theorem copy_history_bijective (t : ℕ) (fixed : ℤ → Bool) :
    Function.Bijective (fun (w : Fin t → Bool) (i : Fin t) =>
      copyStep^[i.val+1] (fill (fun k => -((k.val : ℤ)+1)) fixed w) 0) := by
  have hp : Function.Injective (fun k : Fin t => -((k.val : ℤ)+1)) := by
    intro i j h
    apply Fin.ext
    simpa using h
  have h (w : Fin t → Bool) (i : Fin t) :
      copyStep^[i.val+1] (fill (fun k => -((k.val : ℤ)+1)) fixed w) 0 = w i := by
    rw [copy_iter, Nat.cast_add, Nat.cast_one, zero_sub]
    exact fill_at hp fixed w i
  simp_rw [h]
  exact Function.bijective_id

def copyCode (t : ℕ) (a : Row t) : Pair :=
  code (fun x y => copyStep^[t] (axisRow (rowAt t a) x y) 0)

theorem copy_code_zero (t : ℕ) (ht : 0 < t) (a : Row t) :
    copyCode t a = zeroMask := by
  simp [copyCode, code, copy_iter, axisRow, zeroMask, show -(t:ℤ) ≠ 0 by omega,
    show -(t:ℤ) ≠ 1 by omega]

/-- Identical sampling scheme to sharedCollision, with Rule 240 in place
of Rule 30. A bijective center history is compatible with maximal collision. -/
def copyCollision (t : ℕ) :=
  avg t (fun a => avg t (fun b => avg t (fun c =>
    if copyCode t (scramble t a b) = copyCode t (scramble t a c) then (1:ℝ) else 0)))

theorem copy_collision_one (t : ℕ) (ht : 0 < t) : copyCollision t = 1 := by
  simp [copyCollision, copy_code_zero t ht, avg_const]

end LeanGCT.Circuit.PairLaw
