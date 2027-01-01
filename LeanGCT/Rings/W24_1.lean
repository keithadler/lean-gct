module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

theorem w24_32 : check 24 16 40 32 = true := by decide +kernel
theorem w24_33 : check 24 16 40 33 = true := by decide +kernel
theorem w24_34 : check 24 16 40 34 = true := by decide +kernel
theorem w24_35 : check 24 16 40 35 = true := by decide +kernel
theorem w24_36 : check 24 16 40 36 = true := by decide +kernel
theorem w24_37 : check 24 16 40 37 = true := by decide +kernel
theorem w24_38 : check 24 16 40 38 = true := by decide +kernel
theorem w24_39 : check 24 16 40 39 = true := by decide +kernel
theorem w24_40 : check 24 16 40 40 = true := by decide +kernel
theorem w24_41 : check 24 16 40 41 = true := by decide +kernel
theorem w24_42 : check 24 16 40 42 = true := by decide +kernel
theorem w24_43 : check 24 16 40 43 = true := by decide +kernel
theorem w24_44 : check 24 16 40 44 = true := by decide +kernel
theorem w24_45 : check 24 16 40 45 = true := by decide +kernel
theorem w24_46 : check 24 16 40 46 = true := by decide +kernel
theorem w24_47 : check 24 16 40 47 = true := by decide +kernel
theorem w24_48 : check 24 16 40 48 = true := by decide +kernel
theorem w24_49 : check 24 16 40 49 = true := by decide +kernel
theorem w24_50 : check 24 16 40 50 = true := by decide +kernel
theorem w24_51 : check 24 16 40 51 = true := by decide +kernel
theorem w24_52 : check 24 16 40 52 = true := by decide +kernel
theorem w24_53 : check 24 16 40 53 = true := by decide +kernel
theorem w24_54 : check 24 16 40 54 = true := by decide +kernel
theorem w24_55 : check 24 16 40 55 = true := by decide +kernel
theorem w24_56 : check 24 16 40 56 = true := by decide +kernel
theorem w24_57 : check 24 16 40 57 = true := by decide +kernel
theorem w24_58 : check 24 16 40 58 = true := by decide +kernel
theorem w24_59 : check 24 16 40 59 = true := by decide +kernel
theorem w24_60 : check 24 16 40 60 = true := by decide +kernel
theorem w24_61 : check 24 16 40 61 = true := by decide +kernel
theorem w24_62 : check 24 16 40 62 = true := by decide +kernel
theorem w24_63 : check 24 16 40 63 = true := by decide +kernel
theorem w24_from32 : Between (fun c => check 24 16 40 c = true) 32 64 :=
  ((((((((((((((((((((((((((((((((Between.nil _ 32).snoc w24_32).snoc w24_33).snoc w24_34).snoc w24_35).snoc w24_36).snoc w24_37).snoc w24_38).snoc w24_39).snoc w24_40).snoc w24_41).snoc w24_42).snoc w24_43).snoc w24_44).snoc w24_45).snoc w24_46).snoc w24_47).snoc w24_48).snoc w24_49).snoc w24_50).snoc w24_51).snoc w24_52).snoc w24_53).snoc w24_54).snoc w24_55).snoc w24_56).snoc w24_57).snoc w24_58).snoc w24_59).snoc w24_60).snoc w24_61).snoc w24_62).snoc w24_63

end LeanGCT.Wide.Rings
