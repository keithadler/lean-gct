import LeanGCT.Rule30
import Lean

open LeanGCT.Circuit

-- The eleven consecutive cells are f g a b l c r d e h i, centered on c.
def letter (i : ℤ) : String :=
  ["f","g","a","b","l","c","r","d","e","h","i"][(i+5).toNat]!

def render : Expr ℤ → String
  | .input i => letter i
  | .bit b => if b then "1" else "0"
  | .inv x => "NOT " ++ render x
  | .gate g x y =>
    let op := match g with
      | .and => " AND "
      | .or => " OR "
      | .xor => " XOR "
    "(" ++ render x ++ op ++ render y ++ ")"

def exampleData (t : ℕ) : Lean.Json :=
  let w := 2*t+1
  let row := fun (m : ℕ) (i : ℤ) => m.testBit (t - i : ℤ).toNat
  let bits := ((List.range (2^w)).reverse.map fun m =>
    if (step30^[t] (row m)) 0 then "1" else "0")
  Lean.Json.mkObj [("source", Lean.toJson (render (iterate30 t 0))),
    ("bits", Lean.toJson (String.join bits))]

def main : IO Unit := IO.println (Lean.toJson ([1,2,3,4,5].map exampleData)).compress
