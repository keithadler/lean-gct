module
public import LeanGCT.Pairs

/-! Written by experiments/zoo/width_certificates.py. Lean checks every number. -/
@[expose] public section
namespace LeanGCT.Classification.Widths
set_option maxRecDepth 100000

theorem gap26_74_8 : between (.coll 1 2) 26 74 0 6 8 22 = true := by
  decide +kernel
theorem one26_74_8 : ¬Small.iso 8 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_8 (by decide) (by decide) rfl)
theorem one26_74_10 : ¬Small.iso 10 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_8 (by decide) (by decide) rfl)
theorem one26_74_14 : ¬Small.iso 14 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_8 (by decide) (by decide) rfl)
theorem one26_74_16 : ¬Small.iso 16 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_8 (by decide) (by decide) rfl)
theorem one26_74_20 : ¬Small.iso 20 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_8 (by decide) (by decide) rfl)
theorem one26_74_22 : ¬Small.iso 22 26 74 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap26_74_8 (by decide) (by decide) rfl)

theorem gap41_57_5 : between (.coll 1 2) 41 57 1 4 5 5 = true := by
  decide +kernel
theorem one41_57_5 : ¬Small.iso 5 41 57 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap41_57_5 (by decide) (by decide) rfl)

theorem gap50_122_5 : between (.coll 1 2) 50 122 1 3 5 5 = true := by
  decide +kernel
theorem one50_122_5 : ¬Small.iso 5 50 122 :=
  trace_separates (.coll 1 2) (by decide) (between_spec gap50_122_5 (by decide) (by decide) rfl)

theorem gap35_43_10 : between (.coll 2 1) 35 43 0 8 10 10 = true := by
  decide +kernel
theorem one35_43_10 : ¬Small.iso 10 35 43 :=
  trace_separates (.coll 2 1) (by decide) (between_spec gap35_43_10 (by decide) (by decide) rfl)

theorem gap38_60_5 : between (.coll 2 1) 38 60 1 2 5 5 = true := by
  decide +kernel
theorem one38_60_5 : ¬Small.iso 5 38 60 :=
  trace_separates (.coll 2 1) (by decide) (between_spec gap38_60_5 (by decide) (by decide) rfl)

end LeanGCT.Classification.Widths
