module
public import LeanGCT.Widths.Data

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

theorem block4 : block extra.far extra.one 24 12 entries 28 10 = true := by decide +kernel

end LeanGCT.Classification.Widths
