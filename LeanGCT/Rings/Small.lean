module
public import LeanGCT.Loops

/-! Written by experiments/zoo/ring_certificates.py. Lean's kernel evaluates every check. -/
@[expose] public section
namespace LeanGCT.Wide.Rings

theorem w1_0 : check 1 1 1 0 = true := by decide +kernel
theorem w1_from0 : Between (fun c => check 1 1 1 c = true) 0 1 :=
  (Between.nil _ 0).snoc w1_0

theorem w2_0 : check 2 2 1 0 = true := by decide +kernel
theorem w2_from0 : Between (fun c => check 2 2 1 c = true) 0 1 :=
  (Between.nil _ 0).snoc w2_0

theorem w3_0 : check 3 3 1 0 = true := by decide +kernel
theorem w3_from0 : Between (fun c => check 3 3 1 c = true) 0 1 :=
  (Between.nil _ 0).snoc w3_0

theorem w4_0 : check 4 4 4 0 = true := by decide +kernel
theorem w4_from0 : Between (fun c => check 4 4 4 c = true) 0 1 :=
  (Between.nil _ 0).snoc w4_0

theorem w5_0 : check 5 5 4 0 = true := by decide +kernel
theorem w5_from0 : Between (fun c => check 5 5 4 c = true) 0 1 :=
  (Between.nil _ 0).snoc w5_0

theorem w6_0 : check 6 6 5 0 = true := by decide +kernel
theorem w6_from0 : Between (fun c => check 6 6 5 c = true) 0 1 :=
  (Between.nil _ 0).snoc w6_0

theorem w7_0 : check 7 7 6 0 = true := by decide +kernel
theorem w7_from0 : Between (fun c => check 7 7 6 c = true) 0 1 :=
  (Between.nil _ 0).snoc w7_0

theorem w8_0 : check 8 8 10 0 = true := by decide +kernel
theorem w8_from0 : Between (fun c => check 8 8 10 c = true) 0 1 :=
  (Between.nil _ 0).snoc w8_0

theorem w9_0 : check 9 9 8 0 = true := by decide +kernel
theorem w9_from0 : Between (fun c => check 9 9 8 c = true) 0 1 :=
  (Between.nil _ 0).snoc w9_0

theorem w10_0 : check 10 10 12 0 = true := by decide +kernel
theorem w10_from0 : Between (fun c => check 10 10 12 c = true) 0 1 :=
  (Between.nil _ 0).snoc w10_0

theorem w11_0 : check 11 11 22 0 = true := by decide +kernel
theorem w11_from0 : Between (fun c => check 11 11 22 c = true) 0 1 :=
  (Between.nil _ 0).snoc w11_0

theorem w12_0 : check 12 12 18 0 = true := by decide +kernel
theorem w12_from0 : Between (fun c => check 12 12 18 c = true) 0 1 :=
  (Between.nil _ 0).snoc w12_0

theorem w13_0 : check 13 13 29 0 = true := by decide +kernel
theorem w13_from0 : Between (fun c => check 13 13 29 c = true) 0 1 :=
  (Between.nil _ 0).snoc w13_0

theorem w14_0 : check 14 14 26 0 = true := by decide +kernel
theorem w14_from0 : Between (fun c => check 14 14 26 c = true) 0 1 :=
  (Between.nil _ 0).snoc w14_0

theorem w15_0 : check 15 15 25 0 = true := by decide +kernel
theorem w15_from0 : Between (fun c => check 15 15 25 c = true) 0 1 :=
  (Between.nil _ 0).snoc w15_0

theorem w16_0 : check 16 16 26 0 = true := by decide +kernel
theorem w16_from0 : Between (fun c => check 16 16 26 c = true) 0 1 :=
  (Between.nil _ 0).snoc w16_0

theorem w17_0 : check 17 16 28 0 = true := by decide +kernel
theorem w17_1 : check 17 16 28 1 = true := by decide +kernel
theorem w17_from0 : Between (fun c => check 17 16 28 c = true) 0 2 :=
  ((Between.nil _ 0).snoc w17_0).snoc w17_1

theorem w18_0 : check 18 16 26 0 = true := by decide +kernel
theorem w18_1 : check 18 16 26 1 = true := by decide +kernel
theorem w18_2 : check 18 16 26 2 = true := by decide +kernel
theorem w18_3 : check 18 16 26 3 = true := by decide +kernel
theorem w18_from0 : Between (fun c => check 18 16 26 c = true) 0 4 :=
  ((((Between.nil _ 0).snoc w18_0).snoc w18_1).snoc w18_2).snoc w18_3

theorem w19_0 : check 19 16 32 0 = true := by decide +kernel
theorem w19_1 : check 19 16 32 1 = true := by decide +kernel
theorem w19_2 : check 19 16 32 2 = true := by decide +kernel
theorem w19_3 : check 19 16 32 3 = true := by decide +kernel
theorem w19_4 : check 19 16 32 4 = true := by decide +kernel
theorem w19_5 : check 19 16 32 5 = true := by decide +kernel
theorem w19_6 : check 19 16 32 6 = true := by decide +kernel
theorem w19_7 : check 19 16 32 7 = true := by decide +kernel
theorem w19_from0 : Between (fun c => check 19 16 32 c = true) 0 8 :=
  ((((((((Between.nil _ 0).snoc w19_0).snoc w19_1).snoc w19_2).snoc w19_3).snoc w19_4).snoc w19_5).snoc w19_6).snoc w19_7

theorem w20_0 : check 20 16 33 0 = true := by decide +kernel
theorem w20_1 : check 20 16 33 1 = true := by decide +kernel
theorem w20_2 : check 20 16 33 2 = true := by decide +kernel
theorem w20_3 : check 20 16 33 3 = true := by decide +kernel
theorem w20_4 : check 20 16 33 4 = true := by decide +kernel
theorem w20_5 : check 20 16 33 5 = true := by decide +kernel
theorem w20_6 : check 20 16 33 6 = true := by decide +kernel
theorem w20_7 : check 20 16 33 7 = true := by decide +kernel
theorem w20_8 : check 20 16 33 8 = true := by decide +kernel
theorem w20_9 : check 20 16 33 9 = true := by decide +kernel
theorem w20_10 : check 20 16 33 10 = true := by decide +kernel
theorem w20_11 : check 20 16 33 11 = true := by decide +kernel
theorem w20_12 : check 20 16 33 12 = true := by decide +kernel
theorem w20_13 : check 20 16 33 13 = true := by decide +kernel
theorem w20_14 : check 20 16 33 14 = true := by decide +kernel
theorem w20_15 : check 20 16 33 15 = true := by decide +kernel
theorem w20_from0 : Between (fun c => check 20 16 33 c = true) 0 16 :=
  ((((((((((((((((Between.nil _ 0).snoc w20_0).snoc w20_1).snoc w20_2).snoc w20_3).snoc w20_4).snoc w20_5).snoc w20_6).snoc w20_7).snoc w20_8).snoc w20_9).snoc w20_10).snoc w20_11).snoc w20_12).snoc w20_13).snoc w20_14).snoc w20_15

end LeanGCT.Wide.Rings
