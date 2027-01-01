module
public import LeanGCT.Pairs

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

theorem gap54_110_5 : between (.coll 1 2) 54 110 1 4 5 7 = true := by
  decide +kernel
theorem one54_110_5 : ¬Small.iso 5 54 110 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap54_110_5 (by decide) (by decide) rfl)
theorem one54_110_7 : ¬Small.iso 7 54 110 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap54_110_5 (by decide) (by decide) rfl)

theorem gap42_56_5 : between (.coll 1 2) 42 56 1 2 5 5 = true := by
  decide +kernel
theorem one42_56_5 : ¬Small.iso 5 42 56 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap42_56_5 (by decide) (by decide) rfl)

theorem gap56_58_5 : between (.coll 1 2) 56 58 1 4 5 5 = true := by
  decide +kernel
theorem one56_58_5 : ¬Small.iso 5 56 58 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap56_58_5 (by decide) (by decide) rfl)

theorem gap25_27_7 : between (.coll 2 1) 25 27 1 3 7 7 = true := by
  decide +kernel
theorem one25_27_7 : ¬Small.iso 7 25 27 :=
  trace_separates (.coll 2 1) (by decide) (between_spec gap25_27_7 (by decide) (by decide) rfl)

end LeanGCT.Classification.Widths
