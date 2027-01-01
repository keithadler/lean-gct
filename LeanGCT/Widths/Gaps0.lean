module
public import LeanGCT.Pairs

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

theorem gap10_24_5 : between (.coll 1 2) 10 24 1 6 5 23 = true := by
  decide +kernel
theorem one10_24_5 : ¬Small.iso 5 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_7 : ¬Small.iso 7 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_9 : ¬Small.iso 9 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_11 : ¬Small.iso 11 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_13 : ¬Small.iso 13 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_15 : ¬Small.iso 15 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_17 : ¬Small.iso 17 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_19 : ¬Small.iso 19 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_21 : ¬Small.iso 21 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)
theorem one10_24_23 : ¬Small.iso 23 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_5 (by decide) (by decide) rfl)

theorem gap10_24_6 : between (.coll 1 2) 10 24 0 7 6 6 = true := by
  decide +kernel
theorem one10_24_6 : ¬Small.iso 6 10 24 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap10_24_6 (by decide) (by decide) rfl)

theorem gap42_58_5 : between (.coll 1 2) 42 58 1 2 5 5 = true := by
  decide +kernel
theorem one42_58_5 : ¬Small.iso 5 42 58 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap42_58_5 (by decide) (by decide) rfl)

theorem gap134_142_5 : between (.coll 1 2) 134 142 1 3 5 5 = true := by
  decide +kernel
theorem one134_142_5 : ¬Small.iso 5 134 142 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap134_142_5 (by decide) (by decide) rfl)

theorem gap35_43_7 : between (.coll 2 1) 35 43 1 3 7 7 = true := by
  decide +kernel
theorem one35_43_7 : ¬Small.iso 7 35 43 :=
  trace_separates (.coll 2 1) (by decide) (between_spec gap35_43_7 (by decide) (by decide) rfl)

end LeanGCT.Classification.Widths
