import LeanGCT.Timing
import Lean

/-! Run netlists with the same `step` and `edge` the timing theorems are about.
Reads test cases from the browser simulator and checks every wire at every tick. -/

open LeanGCT.Circuit.Timing Lean

structure Case where
  name : String
  kinds : Array String
  inputs : Array (Array Nat)
  rank : Array Nat
  cyclic : Bool
  period : Nat
  /-- One string of bits per wire, one bit per gate delay. -/
  waves : Array String
  deriving FromJson

def driver (kind : String) (xs : List Nat) : Except String (Driver Nat) :=
  match kind, xs with
  | "INPUT", [] => .ok .input
  | "DFF", [d] => .ok (.reg d)
  | "AND", xs => .ok (.comb .and xs)
  | "NAND", xs => .ok (.comb .nand xs)
  | "OR", xs => .ok (.comb .or xs)
  | "NOR", xs => .ok (.comb .nor xs)
  | "XOR", xs => .ok (.comb .xor xs)
  | "XNOR", xs => .ok (.comb .xnor xs)
  | "NOT", [x] => .ok (.comb .not [x])
  | "BUFF", [x] => .ok (.comb .buff [x])
  | k, _ => .error s!"Unexpected gate {k}"

def check (c : Case) : Except String Nat := do
  let n := c.kinds.size
  let drivers ← (c.kinds.zip c.inputs).mapM fun (k, xs) => driver k xs.toList
  let net : Netlist Nat := fun v => drivers[v]?.getD .input
  let waves := c.waves.map fun w => w.toList.toArray.map (· == '1')
  let ticks := (waves[0]?.getD #[]).size
  if ticks == 0 then throw s!"{c.name}: empty trace"
  -- The two hypotheses of `cycle_settled`, checked on this circuit.
  unless c.cyclic do
    for v in [0:n] do
      unless c.rank[v]! + 1 ≤ c.period do throw s!"{c.name}: period too short"
      if let .comb _ xs := net v then
        unless 0 < c.rank[v]! && xs.all (fun u => c.rank[u]! < c.rank[v]!) do
          throw s!"{c.name}: bad rank at wire {v}"
  let mut now := waves.map (·[0]!)
  for t in [1:ticks] do
    let old := now
    let s := fun v => old[v]!
    let next := if t % c.period == 0 then edge net (fun v => waves[v]![t]!) s else step net s
    now := (Array.range n).map next
    for v in [0:n] do
      unless now[v]! == waves[v]![t]! do throw s!"{c.name}: wire {v} differs at tick {t}"
  return n * (ticks - 1)

def main (args : List String) : IO UInt32 := do
  let some path := args.head? | throw <| IO.userError "Pass the JSON written by scripts/machine-test.mjs"
  let cases ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Case))
  if cases.isEmpty then throw <| IO.userError "No test cases"
  let mut total := 0
  for c in cases do
    let k ← IO.ofExcept (check c)
    total := total + k
    unless c.name.startsWith "random" do
      IO.println s!"{c.name}: Lean and the browser agree on {k} wire values"
  IO.println s!"All {cases.size} circuits agree on {total} wire values"
  -- The comparison must also notice errors. Flip one late bit in each trace.
  for c in cases do
    let v := c.waves.size - 1
    let w := c.waves[v]!.toList
    let bad := String.ofList (w.set (w.length - 1) (if w.getLast? == some '1' then '0' else '1'))
    if let .ok _ := check { c with waves := c.waves.set! v bad } then
      -- Input waves are given, so a changed input bit is a different experiment.
      unless c.kinds[v]! == "INPUT" do
        throw <| IO.userError s!"{c.name}: a corrupted trace was accepted"
  IO.println "Corrupted traces are rejected"
  return 0
