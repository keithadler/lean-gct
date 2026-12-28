import Lean
import LeanGCT.Circuit

open Lean LeanGCT.Circuit

/-- The widget uses letters l, c, r for the three inputs. -/
def displayRule : LeanGCT.Circuit.Expr (Fin 3) → String
  | .input i => if i = 0 then "l" else if i = 1 then "c" else "r"
  | .bit b => if b then "1" else "0"
  | .inv x => "NOT (" ++ displayRule x ++ ")"
  | .gate g x y =>
    let op := match g with
      | .and => " AND "
      | .or => " OR "
      | .xor => " XOR "
    displayRule x ++ op ++ "(" ++ displayRule y ++ ")"

@[widget_module]
def CircuitWidget : Widget.Module where
  javascript := include_str "widget" / "Circuit.js"

-- Place the cursor on the next line in Lean Studio and open Infoview.
#widget CircuitWidget with Json.mkObj [("source", toJson (displayRule rule30))]
