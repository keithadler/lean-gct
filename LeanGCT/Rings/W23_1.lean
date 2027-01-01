module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

theorem w23_32 : check 23 16 41 32 = true := by decide +kernel
theorem w23_33 : check 23 16 41 33 = true := by decide +kernel
theorem w23_34 : check 23 16 41 34 = true := by decide +kernel
theorem w23_35 : check 23 16 41 35 = true := by decide +kernel
theorem w23_36 : check 23 16 41 36 = true := by decide +kernel
theorem w23_37 : check 23 16 41 37 = true := by decide +kernel
theorem w23_38 : check 23 16 41 38 = true := by decide +kernel
theorem w23_39 : check 23 16 41 39 = true := by decide +kernel
theorem w23_40 : check 23 16 41 40 = true := by decide +kernel
theorem w23_41 : check 23 16 41 41 = true := by decide +kernel
theorem w23_42 : check 23 16 41 42 = true := by decide +kernel
theorem w23_43 : check 23 16 41 43 = true := by decide +kernel
theorem w23_44 : check 23 16 41 44 = true := by decide +kernel
theorem w23_45 : check 23 16 41 45 = true := by decide +kernel
theorem w23_46 : check 23 16 41 46 = true := by decide +kernel
theorem w23_47 : check 23 16 41 47 = true := by decide +kernel
theorem w23_48 : check 23 16 41 48 = true := by decide +kernel
theorem w23_49 : check 23 16 41 49 = true := by decide +kernel
theorem w23_50 : check 23 16 41 50 = true := by decide +kernel
theorem w23_51 : check 23 16 41 51 = true := by decide +kernel
theorem w23_52 : check 23 16 41 52 = true := by decide +kernel
theorem w23_53 : check 23 16 41 53 = true := by decide +kernel
theorem w23_54 : check 23 16 41 54 = true := by decide +kernel
theorem w23_55 : check 23 16 41 55 = true := by decide +kernel
theorem w23_56 : check 23 16 41 56 = true := by decide +kernel
theorem w23_57 : check 23 16 41 57 = true := by decide +kernel
theorem w23_58 : check 23 16 41 58 = true := by decide +kernel
theorem w23_59 : check 23 16 41 59 = true := by decide +kernel
theorem w23_60 : check 23 16 41 60 = true := by decide +kernel
theorem w23_61 : check 23 16 41 61 = true := by decide +kernel
theorem w23_62 : check 23 16 41 62 = true := by decide +kernel
theorem w23_63 : check 23 16 41 63 = true := by decide +kernel
theorem w23_from32 : Between (fun c => check 23 16 41 c = true) 32 64 :=
  ((((((((((((((((((((((((((((((((Between.nil _ 32).snoc w23_32).snoc w23_33).snoc w23_34).snoc w23_35).snoc w23_36).snoc w23_37).snoc w23_38).snoc w23_39).snoc w23_40).snoc w23_41).snoc w23_42).snoc w23_43).snoc w23_44).snoc w23_45).snoc w23_46).snoc w23_47).snoc w23_48).snoc w23_49).snoc w23_50).snoc w23_51).snoc w23_52).snoc w23_53).snoc w23_54).snoc w23_55).snoc w23_56).snoc w23_57).snoc w23_58).snoc w23_59).snoc w23_60).snoc w23_61).snoc w23_62).snoc w23_63

end LeanGCT.Wide.Rings
