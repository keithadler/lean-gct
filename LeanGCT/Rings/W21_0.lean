module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

theorem w21_0 : check 21 16 31 0 = true := by decide +kernel
theorem w21_1 : check 21 16 31 1 = true := by decide +kernel
theorem w21_2 : check 21 16 31 2 = true := by decide +kernel
theorem w21_3 : check 21 16 31 3 = true := by decide +kernel
theorem w21_4 : check 21 16 31 4 = true := by decide +kernel
theorem w21_5 : check 21 16 31 5 = true := by decide +kernel
theorem w21_6 : check 21 16 31 6 = true := by decide +kernel
theorem w21_7 : check 21 16 31 7 = true := by decide +kernel
theorem w21_8 : check 21 16 31 8 = true := by decide +kernel
theorem w21_9 : check 21 16 31 9 = true := by decide +kernel
theorem w21_10 : check 21 16 31 10 = true := by decide +kernel
theorem w21_11 : check 21 16 31 11 = true := by decide +kernel
theorem w21_12 : check 21 16 31 12 = true := by decide +kernel
theorem w21_13 : check 21 16 31 13 = true := by decide +kernel
theorem w21_14 : check 21 16 31 14 = true := by decide +kernel
theorem w21_15 : check 21 16 31 15 = true := by decide +kernel
theorem w21_16 : check 21 16 31 16 = true := by decide +kernel
theorem w21_17 : check 21 16 31 17 = true := by decide +kernel
theorem w21_18 : check 21 16 31 18 = true := by decide +kernel
theorem w21_19 : check 21 16 31 19 = true := by decide +kernel
theorem w21_20 : check 21 16 31 20 = true := by decide +kernel
theorem w21_21 : check 21 16 31 21 = true := by decide +kernel
theorem w21_22 : check 21 16 31 22 = true := by decide +kernel
theorem w21_23 : check 21 16 31 23 = true := by decide +kernel
theorem w21_24 : check 21 16 31 24 = true := by decide +kernel
theorem w21_25 : check 21 16 31 25 = true := by decide +kernel
theorem w21_26 : check 21 16 31 26 = true := by decide +kernel
theorem w21_27 : check 21 16 31 27 = true := by decide +kernel
theorem w21_28 : check 21 16 31 28 = true := by decide +kernel
theorem w21_29 : check 21 16 31 29 = true := by decide +kernel
theorem w21_30 : check 21 16 31 30 = true := by decide +kernel
theorem w21_31 : check 21 16 31 31 = true := by decide +kernel
theorem w21_from0 : Between (fun c => check 21 16 31 c = true) 0 32 :=
  ((((((((((((((((((((((((((((((((Between.nil _ 0).snoc w21_0).snoc w21_1).snoc w21_2).snoc w21_3).snoc w21_4).snoc w21_5).snoc w21_6).snoc w21_7).snoc w21_8).snoc w21_9).snoc w21_10).snoc w21_11).snoc w21_12).snoc w21_13).snoc w21_14).snoc w21_15).snoc w21_16).snoc w21_17).snoc w21_18).snoc w21_19).snoc w21_20).snoc w21_21).snoc w21_22).snoc w21_23).snoc w21_24).snoc w21_25).snoc w21_26).snoc w21_27).snoc w21_28).snoc w21_29).snoc w21_30).snoc w21_31

end LeanGCT.Wide.Rings
