import LeanGCT.Classification
import Lean

/-! Read the public CSV as data. Check the parsed numbers against the definitions
used by the classification theorem, with reduction in the Lean kernel. -/
open Lean Elab Command LeanGCT.Classification LeanGCT.Twins

def expectedRow (r : ℕ) : List ℕ :=
  [r, rep r, fixed code3 (cube (wolfram r)), collisions code3 (wolfram r),
   fixed code4 (wolfram r), collisions code4 (wolfram r)]

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
run_cmd do
  let csv ← IO.FS.readFile "docs/classification.csv"
  let header := "rule,representative,fixed_after_3_width_3,collisions_width_3,fixed_after_1_width_4,collisions_width_4"
  let lines := csv.trimAscii.toString.splitOn "\n"
  unless lines.head? == some header do throwError "Unexpected classification header"
  let data ← lines.drop 1 |>.mapM fun line =>
    (line.splitOn ",").mapM fun v => do
      let some n := v.toNat? | throwError "Invalid natural number in classification CSV"
      pure n
  unless data.length == 256 do throwError "Expected 256 rules"
  for i in [:16] do
    let chunk := (data.drop (16*i)).take 16
    let part := (List.range 16).map (· + 16*i)
    elabCommand (← `(example : List.map expectedRow $(quote part) = $(quote chunk) := by
      decide +kernel))
  logInfo "Checked all 256 CSV rows against the kernel definitions"
