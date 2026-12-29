module
public import LeanGCT.Threshold

/-! Exact class counts for every nonempty subset of the first four ring sizes. -/
@[expose] public section
namespace LeanGCT.Classification.Small
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem census1 : HasClasses [1] 3 := by
  let f : Four → List ℕ := fun t => [t.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census2 : HasClasses [2] 9 := by
  let f : Four → List ℕ := fun t => [t.2.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width2 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census3 : HasClasses [3] 40 := by
  let f : Four → List ℕ := fun t => [t.2.2.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width3 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census4 : HasClasses [4] 82 := by
  let f : Four → List ℕ := fun t => [t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census12 : HasClasses [1, 2] 10 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width2 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census13 : HasClasses [1, 3] 40 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.2.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width3 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census14 : HasClasses [1, 4] 86 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census23 : HasClasses [2, 3] 75 := by
  let f : Four → List ℕ := fun t => [t.2.1, t.2.2.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width2 ha hb, width3 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census24 : HasClasses [2, 4] 83 := by
  let f : Four → List ℕ := fun t => [t.2.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width2 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census34 : HasClasses [3, 4] 88 := by
  let f : Four → List ℕ := fun t => [t.2.2.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width3 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census123 : HasClasses [1, 2, 3] 75 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.1, t.2.2.1]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width2 ha hb, width3 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census124 : HasClasses [1, 2, 4] 86 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width2 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census134 : HasClasses [1, 3, 4] 88 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.2.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width3 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census234 : HasClasses [2, 3, 4] 88 := by
  let f : Four → List ℕ := fun t => [t.2.1, t.2.2.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width2 ha hb, width3 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem census1234 : HasClasses [1, 2, 3, 4] 88 := by
  let f : Four → List ℕ := fun t => [t.1, t.2.1, t.2.2.1, t.2.2.2]
  refine ⟨f ∘ stats, ?_, ?_⟩
  · intro a b ha hb
    simp [Joint, f, stats, width1 ha hb, width2 ha hb, width3 ha hb, width4 ha hb]
  · rw [countVia stats f statsRep]
    unfold f
    decide +kernel

theorem deletion0 :
    ((Finset.range 256).image (omitOne 0 ∘ signature)).card = 76 := by
  rw [countVia signature _ sigRep]
  decide +kernel

theorem deletion1 :
    ((Finset.range 256).image (omitOne 1 ∘ signature)).card = 82 := by
  rw [countVia signature _ sigRep]
  decide +kernel

theorem deletion2 :
    ((Finset.range 256).image (omitOne 2 ∘ signature)).card = 80 := by
  rw [countVia signature _ sigRep]
  decide +kernel

theorem deletion3 :
    ((Finset.range 256).image (omitOne 3 ∘ signature)).card = 51 := by
  rw [countVia signature _ sigRep]
  decide +kernel

end LeanGCT.Classification.Small
