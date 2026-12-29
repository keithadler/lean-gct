module
public import Mathlib.Data.Fintype.EquivFin

/-! Extending an identification of image states by matching their remaining parents. -/
@[expose] public section
namespace LeanGCT.Fiber
open Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] (f label embed : X → X) (P : X → Prop)

def target (y : X) := ∃ x, P x ∧ embed x = y

variable (compatible : ∀ x, P x → label (embed x) = f x)
  (injectiveOn : ∀ {x y}, P x → P y → embed x = embed y → x = y)
  (fibers : ∀ s, #{x | f x = s} = #{x | label x = s})

include compatible injectiveOn fibers

private theorem leafCount (s : X) :
    Fintype.card {x : X // f x = s ∧ ¬P x} =
    Fintype.card {y : X // label y = s ∧ ¬target embed P y} := by
  have z : #{x : X | f x = s ∧ P x} =
      #{y : X | label y = s ∧ target embed P y} := by
    apply card_bij (fun x _ => embed x)
    · intro x hx
      simp at hx
      rw [mem_filter]; simp [compatible x hx.2, hx.1, target]
      exact ⟨x,hx.2,rfl⟩
    · intro x hx y hy he
      simp at hx hy
      exact injectiveOn hx.2 hy.2 he
    · intro y hy
      rw [mem_filter] at hy; simp [target] at hy
      obtain ⟨a,x,b,rfl⟩ := hy
      rw [compatible x b] at a
      exact ⟨x,by simp [a,b],rfl⟩
  have a := card_filter_add_card_filter_not (s := {x : X | f x = s}) P
  have b := card_filter_add_card_filter_not (s := {x : X | label x = s}) (target embed P)
  simp only [filter_filter] at a b
  rw [Fintype.card_subtype, Fintype.card_subtype]
  rw [z, fibers] at a
  exact Nat.add_left_cancel (a.trans b.symm)

/-- Extend a prescribed partial injection to an equivalence over the labels.
The label maps are f and label. The prescribed map embed need only be
injective on the selected states. -/
theorem extend :
    ∃ e : X ≃ X, (∀ x, label (e x) = f x) ∧ ∀ x, P x → e x = embed x := by
  let L (s : X) := Fintype.equivOfCardEq (leafCount f label embed P compatible injectiveOn fibers s)
  let H (x : X) := if h : P x then embed x else (L (f x) ⟨x,rfl,h⟩).val
  have prop (x : X) : label (H x) = f x ∧ (target embed P (H x) ↔ P x) := by
    unfold H
    split
    next h => exact ⟨compatible x h,iff_of_true ⟨x,h,rfl⟩ h⟩
    next h =>
      have a := (L (f x) ⟨x,rfl,h⟩).property
      exact ⟨a.1,iff_of_false a.2 h⟩
  have inj : Function.Injective H := by
    intro x y he
    have eq := (prop x).1.symm.trans ((congrArg label he).trans (prop y).1)
    have iffxy : P x ↔ P y := by rw [← (prop x).2, ← (prop y).2, he]
    by_cases hx : P x
    · have hy := iffxy.mp hx
      apply injectiveOn hx hy
      simpa [H,hx,hy] using he
    · have hy := mt iffxy.mpr hx
      have aux (s : X) (a : f x = s) (b : f y = s) :
          (L s ⟨x,a,hx⟩).val = (L s ⟨y,b,hy⟩).val → x = y :=
        fun h => congrArg Subtype.val ((L s).injective (Subtype.ext h))
      apply aux (f x) rfl eq.symm
      have hh (u : X) (hu : ¬P u) (s : X) (a : f u = s) :
          H u = (L s ⟨u,a,hu⟩).val := by subst s; simp [H,hu]
      rw [← hh x hx _ rfl, ← hh y hy _ eq.symm, he]
  refine ⟨Equiv.ofBijective H ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
    fun x => (prop x).1, ?_⟩
  intro x hx
  change H x = embed x
  simp [H,hx]

/-- A single bijection works simultaneously for every decoding map whose
outputs lie in the selected set, even when the map changes between steps. -/
theorem simultaneous :
    ∃ e : X ≃ X, ∀ T : X → X, (∀ x, P (T (f x))) →
      ∀ x, e (T (f x)) = embed (T (label (e x))) := by
  obtain ⟨e,he,hp⟩ := extend f label embed P compatible injectiveOn fibers
  exact ⟨e,fun T h x => by rw [he, hp _ (h x)]⟩

end LeanGCT.Fiber
