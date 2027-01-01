module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

theorem w22_32 : check 22 16 40 32 = true := by decide +kernel
theorem w22_33 : check 22 16 40 33 = true := by decide +kernel
theorem w22_34 : check 22 16 40 34 = true := by decide +kernel
theorem w22_35 : check 22 16 40 35 = true := by decide +kernel
theorem w22_36 : check 22 16 40 36 = true := by decide +kernel
theorem w22_37 : check 22 16 40 37 = true := by decide +kernel
theorem w22_38 : check 22 16 40 38 = true := by decide +kernel
theorem w22_39 : check 22 16 40 39 = true := by decide +kernel
theorem w22_40 : check 22 16 40 40 = true := by decide +kernel
theorem w22_41 : check 22 16 40 41 = true := by decide +kernel
theorem w22_42 : check 22 16 40 42 = true := by decide +kernel
theorem w22_43 : check 22 16 40 43 = true := by decide +kernel
theorem w22_44 : check 22 16 40 44 = true := by decide +kernel
theorem w22_45 : check 22 16 40 45 = true := by decide +kernel
theorem w22_46 : check 22 16 40 46 = true := by decide +kernel
theorem w22_47 : check 22 16 40 47 = true := by decide +kernel
theorem w22_48 : check 22 16 40 48 = true := by decide +kernel
theorem w22_49 : check 22 16 40 49 = true := by decide +kernel
theorem w22_50 : check 22 16 40 50 = true := by decide +kernel
theorem w22_51 : check 22 16 40 51 = true := by decide +kernel
theorem w22_52 : check 22 16 40 52 = true := by decide +kernel
theorem w22_53 : check 22 16 40 53 = true := by decide +kernel
theorem w22_54 : check 22 16 40 54 = true := by decide +kernel
theorem w22_55 : check 22 16 40 55 = true := by decide +kernel
theorem w22_56 : check 22 16 40 56 = true := by decide +kernel
theorem w22_57 : check 22 16 40 57 = true := by decide +kernel
theorem w22_58 : check 22 16 40 58 = true := by decide +kernel
theorem w22_59 : check 22 16 40 59 = true := by decide +kernel
theorem w22_60 : check 22 16 40 60 = true := by decide +kernel
theorem w22_61 : check 22 16 40 61 = true := by decide +kernel
theorem w22_62 : check 22 16 40 62 = true := by decide +kernel
theorem w22_63 : check 22 16 40 63 = true := by decide +kernel
theorem w22_from32 : Between (fun c => check 22 16 40 c = true) 32 64 :=
  ((((((((((((((((((((((((((((((((Between.nil _ 32).snoc w22_32).snoc w22_33).snoc w22_34).snoc w22_35).snoc w22_36).snoc w22_37).snoc w22_38).snoc w22_39).snoc w22_40).snoc w22_41).snoc w22_42).snoc w22_43).snoc w22_44).snoc w22_45).snoc w22_46).snoc w22_47).snoc w22_48).snoc w22_49).snoc w22_50).snoc w22_51).snoc w22_52).snoc w22_53).snoc w22_54).snoc w22_55).snoc w22_56).snoc w22_57).snoc w22_58).snoc w22_59).snoc w22_60).snoc w22_61).snoc w22_62).snoc w22_63

end LeanGCT.Wide.Rings
