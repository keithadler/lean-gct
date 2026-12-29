module
public import LeanGCT.SmallCertificates

/-! Sharp threshold and irredundancy for elementary rule tests. -/
@[expose] public section
namespace LeanGCT.Classification.Small
open Twins
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

abbrev Four := ℕ × ℕ × ℕ × ℕ
def signature (r : ℕ) : Four :=
  (fixed code3 (cube (wolfram r)), collisions code3 (wolfram r),
   fixed code4 (wolfram r), collisions code4 (wolfram r))

theorem complete {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    Uniform a b ↔ signature a = signature b := by
  constructor
  · intro h
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have t : Conjugate (cube (wolfram (n:=3) a)) (cube (wolfram b)) := by
      obtain ⟨e,he⟩ := h3
      exact ⟨e,fun x => by simp only [cube,he]⟩
    unfold signature
    rw [(preserves enum3 t).1,(preserves enum3 h3).2,
      (preserves enum4 h4).1,(preserves enum4 h4).2]
  · intro h
    apply same_uniform ha hb
    simp only [signature,Prod.mk.injEq] at h
    unfold rep key
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]

def Joint (ns : List ℕ) (a b : ℕ) := ∀ n ∈ ns, iso n a b
def Sufficient (ns : List ℕ) :=
  ∀ a b : ℕ, a < 256 → b < 256 → Joint ns a b → Uniform a b

theorem threshold (ns : List ℕ) (small : ∀ n ∈ ns, 1 ≤ n ∧ n ≤ 4) :
    Sufficient ns ↔ 3 ∈ ns ∧ 4 ∈ ns := by
  constructor
  · intro h
    constructor
    · by_contra miss
      apply (by decide +kernel : rep 25 ≠ rep 45)
      apply (classification (by decide) (by decide)).mp
      apply h _ _ (by decide) (by decide)
      intro n hn
      have := small n hn
      have ne : n ≠ 3 := fun e => miss (e ▸ hn)
      have : n = 1 ∨ n = 2 ∨ n = 4 := by omega
      rcases this with rfl|rfl|rfl
      · exact (width1 (by decide) (by decide)).mpr (by decide +kernel)
      · exact (width2 (by decide) (by decide)).mpr (by decide +kernel)
      · exact (width4 (by decide) (by decide)).mpr (by decide +kernel)
    · by_contra miss
      apply (by decide +kernel : rep 8 ≠ rep 18)
      apply (classification (by decide) (by decide)).mp
      apply h _ _ (by decide) (by decide)
      intro n hn
      have := small n hn
      have ne : n ≠ 4 := fun e => miss (e ▸ hn)
      have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl|rfl|rfl
      · exact (width1 (by decide) (by decide)).mpr (by decide +kernel)
      · exact (width2 (by decide) (by decide)).mpr (by decide +kernel)
      · exact (width3 (by decide) (by decide)).mpr (by decide +kernel)
  · rintro ⟨u,v⟩ a b ha hb h
    exact (two_widths ha hb).mpr ⟨h 3 u,h 4 v⟩

def omitOne (i : Fin 4) (t : Four) : ℕ × ℕ × ℕ :=
  let (a,b,c,d) := t
  match i.val with
  | 0 => (b,c,d)
  | 1 => (a,c,d)
  | 2 => (a,b,d)
  | _ => (a,b,c)

theorem irredundant (i : Fin 4) :
    ∃ a b : ℕ, a < 256 ∧ b < 256 ∧
      omitOne i (signature a) = omitOne i (signature b) ∧ ¬Uniform a b := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · refine ⟨2,8,by decide,by decide,by decide +kernel,?_⟩
    rw [classification (by decide) (by decide)]
    decide +kernel
  · refine ⟨6,22,by decide,by decide,by decide +kernel,?_⟩
    rw [classification (by decide) (by decide)]
    decide +kernel
  · refine ⟨12,34,by decide,by decide,by decide +kernel,?_⟩
    rw [classification (by decide) (by decide)]
    decide +kernel
  · refine ⟨2,40,by decide,by decide,by decide +kernel,?_⟩
    rw [classification (by decide) (by decide)]
    decide +kernel

theorem countVia {β : Type} [DecidableEq β] (A : ℕ → Four) (f : Four → β)
    (h : ∀ r, r < 256 → A r = A (rep r)) :
    ((Finset.range 256).image (f ∘ A)).card = ((species.map A).map f).dedup.length := by
  have he : (Finset.range 256).image (f ∘ A) =
      (Finset.range 256).image ((f ∘ A) ∘ rep) :=
    Finset.image_congr fun r hr => congrArg f (h r (Finset.mem_range.mp hr))
  rw [he, ← Finset.image_image, all_reps, ← List.card_toFinset,List.map_map]
  congr 1

def stats (r : ℕ) : Four := (stat1 r,stat2 r,stat3 r,stat4 r)

theorem statsRep (r : ℕ) (hr : r < 256) : stats r = stats (rep r) := by
  have h := symm_uniform (certificate hr).2
  unfold stats
  rw [inv1 (h 1 (by decide)),inv2 (h 2 (by decide)),
      inv3 (h 3 (by decide)),inv4 (h 4 (by decide))]

theorem sigRep (r : ℕ) (hr : r < 256) : signature r = signature (rep r) := by
  have h := symm_uniform (certificate hr).2
  have bound : rep r < 256 := by
    have t : species.all (fun x => decide (x < 256)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp t _ (certificate hr).1)
  exact (complete hr bound).mp h

def HasClasses (ns : List ℕ) (m : ℕ) :=
  ∃ tag : ℕ → List ℕ, (∀ a b, a < 256 → b < 256 → (Joint ns a b ↔ tag a = tag b)) ∧
    ((Finset.range 256).image tag).card = m

end LeanGCT.Classification.Small
