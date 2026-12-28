import Lean
import LeanGCT.Rule30

open Lean

-- The circuit expressions and truth tables come from scripts/Generations.lean.
@[widget_module]
def CircuitWidget : Widget.Module where
  javascript := "const generations = " ++ (include_str "widget" / "Rule30.json") ++
    ";\n" ++ (include_str "widget" / "Circuit.js")

-- Place the cursor on the next line in Lean Studio and open Infoview.
#widget CircuitWidget
