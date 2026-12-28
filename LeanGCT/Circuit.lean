module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LeanGCT.Circuit
open MvPolynomial

inductive Gate where
  | and | or | xor
  deriving Repr, DecidableEq

inductive Expr (V : Type) where
  | input (v : V)
  | bit (b : Bool)
  | inv (x : Expr V)
  | gate (g : Gate) (x y : Expr V)
  deriving Repr

variable {V : Type}

def Gate.eval (g : Gate) (x y : Bool) : Bool :=
  match g with
  | .and => x && y
  | .or => x || y
  | .xor => x ^^ y

def Expr.run (a : V → Bool) : Expr V → Bool
  | .input v => a v
  | .bit b => b
  | .inv x => !(x.run a)
  | .gate g x y => g.eval (x.run a) (y.run a)

def liftBit (b : Bool) : ℤ := if b then 1 else 0

def Gate.poly {R : Type*} [CommRing R] (g : Gate) (x y : R) : R :=
  match g with
  | .and => x * y
  | .or => x + y - x * y
  | .xor => x + y - 2 * x * y

noncomputable def Expr.poly : Expr V → MvPolynomial V ℤ
  | .input v => X v
  | .bit b => C (liftBit b)
  | .inv x => 1 - x.poly
  | .gate g x y => g.poly x.poly y.poly

theorem gate_correct (g : Gate) (a b : Bool) :
    g.poly (liftBit a) (liftBit b) = liftBit (g.eval a b) := by
  cases g <;> cases a <;> cases b <;> decide

/-- The arithmetic circuit agrees at every Boolean vertex, even with repeated inputs. -/
theorem correct (a : V → Bool) (c : Expr V) :
    MvPolynomial.eval (liftBit ∘ a) c.poly = liftBit (c.run a) := by
  induction c with
  | input v => simp [Expr.poly, Expr.run]
  | bit b => simp [Expr.poly, Expr.run]
  | inv x ih =>
    simp only [Expr.poly, Expr.run, map_sub, map_one, ih]
    cases x.run a <;> decide
  | gate g x y hx hy =>
    rw [Expr.poly, Expr.run, ← gate_correct]
    cases g <;> simp [Gate.poly,hx,hy]

/-- Input positions 0, 1 and 2 are the left, center and right cells. -/
def rule30 : Expr (Fin 3) :=
  .gate .xor (.input 0) (.gate .or (.input 1) (.input 2))

theorem rule30_polynomial :
    rule30.poly = (X 0 + X 1 + X 2 - X 1 * X 2 - 2 * X 0 * X 1 -
      2 * X 0 * X 2 + 2 * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  simp only [rule30, Expr.poly, Gate.poly]
  ring

def neighborhood (x y z : Bool) : Fin 3 → Bool :=
  fun i => if i = 0 then x else if i = 1 then y else z

theorem rule30_table :
    [true,false].flatMap (fun x => [true,false].flatMap (fun y =>
      [true,false].map fun z => rule30.run (neighborhood x y z))) =
    [false,false,false,true,true,true,true,false] := by decide

end LeanGCT.Circuit
