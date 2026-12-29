module
public import LeanGCT.Threshold

/-! Pairs of distinct classical representatives merged at one width. -/
@[expose] public section
namespace LeanGCT.Classification.Small

def ties (tag : ℕ → ℕ) : List (ℕ × ℕ) :=
  let labels := species.map fun r => (r,tag r)
  labels.flatMap fun x =>
    (labels.filter fun y => x.1 < y.1 && x.2 == y.2).map fun y => (x.1,y.1)

theorem mem_ties (tag : ℕ → ℕ) (a b : ℕ) :
    (a,b) ∈ ties tag ↔ a ∈ species ∧ b ∈ species ∧ a < b ∧ tag a = tag b := by
  simp [ties, List.mem_flatMap, and_assoc, and_left_comm, and_comm]

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem pairs3 : (ties stat3).length = 76 := by decide +kernel
theorem pairs4 : ties stat4 =
    [(15,170),(23,178),(25,45),(28,78),(77,232),(105,150)] := by decide +kernel

end LeanGCT.Classification.Small
