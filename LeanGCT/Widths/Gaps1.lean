module
public import LeanGCT.Pairs

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

theorem gap26_74_5 : between (.coll 1 2) 26 74 1 6 5 23 = true := by
  decide +kernel
theorem one26_74_5 : ¬Small.iso 5 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)
theorem one26_74_7 : ¬Small.iso 7 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)
theorem one26_74_11 : ¬Small.iso 11 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)
theorem one26_74_13 : ¬Small.iso 13 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)
theorem one26_74_17 : ¬Small.iso 17 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)
theorem one26_74_19 : ¬Small.iso 19 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)
theorem one26_74_23 : ¬Small.iso 23 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_5 (by decide) (by decide) rfl)

theorem gap35_57_5 : between (.coll 1 2) 35 57 1 4 5 5 = true := by
  decide +kernel
theorem one35_57_5 : ¬Small.iso 5 35 57 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap35_57_5 (by decide) (by decide) rfl)

theorem gap43_57_5 : between (.coll 1 2) 43 57 1 4 5 5 = true := by
  decide +kernel
theorem one43_57_5 : ¬Small.iso 5 43 57 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap43_57_5 (by decide) (by decide) rfl)

theorem gap10_24_14 : between (.coll 2 1) 10 24 0 9 14 14 = true := by
  decide +kernel
theorem one10_24_14 : ¬Small.iso 14 10 24 :=
  trace_separates (.coll 2 1) (by decide) (between_spec gap10_24_14 (by decide) (by decide) rfl)

theorem gap56_58_7 : between (.coll 2 1) 56 58 1 4 7 7 = true := by
  decide +kernel
theorem one56_58_7 : ¬Small.iso 7 56 58 :=
  trace_separates (.coll 2 1) (by decide) (between_spec gap56_58_7 (by decide) (by decide) rfl)

end LeanGCT.Classification.Widths
