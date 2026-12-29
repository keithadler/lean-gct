module
public import LeanGCT.Classification

/-! An exact reference decision procedure for a specified width.
Search partial matchings, rejecting collisions and inconsistent edges early.
Worst-case search is factorial. The separate Python tool uses tree types. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins

variable {X : Type} [DecidableEq X] (f g : X → X)

def consistent (a b : X × X) : Prop :=
  (a.1 = b.1 ↔ a.2 = b.2) ∧ (f a.1 = b.1 ↔ g a.2 = b.2)

instance (a b : X × X) : Decidable (consistent f g a b) := by
  unfold consistent; infer_instance

def coherent (p : List (X × X)) : Prop :=
  ∀ a ∈ p, ∀ b ∈ p, consistent f g a b

instance (p : List (X × X)) : Decidable (coherent f g p) := by
  unfold coherent; infer_instance

def search (states : List X) : List X → List (X × X) → Bool
  | [], p => decide (coherent f g p)
  | x :: todo, p => states.any fun y =>
      decide (coherent f g ((x,y)::p)) && search states todo ((x,y)::p)

theorem sound [Finite X] (states todo : List X) (p : List (X × X))
    (cover : ∀ x, x ∈ todo ∨ ∃ y, (x,y) ∈ p)
    (ok : search f g states todo p = true) : Conjugate f g := by
  induction todo generalizing p with
  | nil =>
    have h : coherent f g p := of_decide_eq_true ok
    have total : ∀ x, ∃ y, (x,y) ∈ p := by simpa using cover
    choose e he using total
    have inj : Function.Injective e := fun x y => (h _ (he x) _ (he y)).1.mpr
    refine ⟨Equiv.ofBijective e ⟨inj,Finite.injective_iff_surjective.mp inj⟩, ?_⟩
    intro x
    exact ((h _ (he x) _ (he (f x))).2.mp rfl).symm
  | cons x todo ih =>
    rw [search,List.any_eq_true] at ok
    obtain ⟨y,_,h⟩ := ok
    apply ih ((x,y)::p) _ (Bool.and_eq_true_iff.mp h).2
    intro z
    rcases cover z with h | ⟨w,hw⟩
    · rcases List.mem_cons.mp h with rfl | hz
      · exact Or.inr ⟨y,List.mem_cons_self⟩
      · exact Or.inl hz
    · exact Or.inr ⟨w,List.mem_cons_of_mem _ hw⟩

theorem complete (states todo : List X) (p : List (X × X))
    (full : ∀ x, x ∈ states) (e : X ≃ X) (he : ∀ x, e (f x) = g (e x))
    (agree : ∀ a ∈ p, e a.1 = a.2) : search f g states todo p = true := by
  have good (q : List (X × X)) (hq : ∀ a ∈ q, e a.1 = a.2) :
      coherent f g q := by
    intro a ha b hb
    unfold consistent
    rw [← hq a ha, ← hq b hb, ← he, e.injective.eq_iff, e.injective.eq_iff]
    simp
  induction todo generalizing p with
  | nil => exact decide_eq_true (good p agree)
  | cons x todo ih =>
    rw [search,List.any_eq_true]
    have ok : ∀ a ∈ (x,e x)::p, e a.1 = a.2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · rfl
      · exact agree a h
    exact ⟨e x,full _,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (good _ ok), ih _ ok⟩⟩

def atWidth (n : ℕ) [NeZero n] (a b : ℕ) :=
  search (wolfram a) (wolfram b) (rows n) (rows n) []

theorem atWidth_iff (n : ℕ) [NeZero n] (a b : ℕ) :
    atWidth n a b = true ↔ Conjugate (wolfram (n:=n) a) (wolfram b) := by
  have full (x : Row n) : x ∈ rows n := by
    have inj : Function.Injective (row n) := by
      intro a b h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · simpa only [row, ZMod.val_natCast_of_lt hi] using congrFun h (i : ZMod n)
      · have le : 2^n ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt le),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt le)]
    have nd : (rows n).Nodup := List.Nodup.map inj (List.nodup_finRange _)
    have e : (rows n).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup nd]
      simp [rows,Row,ZMod.card]
    simpa using (show x ∈ (rows n).toFinset by rw [e]; simp)
  constructor
  · exact sound _ _ (rows n) (rows n) [] (fun x => Or.inl (full x))
  · rintro ⟨e,h⟩
    exact complete _ _ (rows n) (rows n) [] full e h (by simp)

end LeanGCT.Classification
