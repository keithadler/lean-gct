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

-- Real netlists over time. LeanGCT/Timing.lean proves why their clocks work.
@[widget_module]
def CircuitsOverTime : Widget.Module where
  javascript := "import * as React from 'react';\n" ++ (include_str "widget" / "Machine.js") ++
    "\nconst machinePage = " ++ (Json.str (include_str "widget" / "Machine.html")).compress ++
    ";\n" ++ (include_str "widget" / "MachineStudio.js")

-- Place the cursor on the next line to open the 3D circuits.
#widget CircuitsOverTime
