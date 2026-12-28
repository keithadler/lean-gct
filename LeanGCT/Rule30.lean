module
public import LeanGCT.Multilinear

@[expose] public section
namespace LeanGCT.Circuit

/-- One synchronous update on a bi-infinite line of cells. -/
def step30 (row : ℤ → Bool) (i : ℤ) : Bool :=
  row (i-1) ^^ (row i || row (i+1))

/-- Unroll the dependency cone at position i for t generations. Shared cells
use the same variable even when reached along different paths. -/
def iterate30 : ℕ → ℤ → Expr ℤ
  | 0, i => .input i
  | t+1, i => .gate .xor (iterate30 t (i-1))
      (.gate .or (iterate30 t i) (iterate30 t (i+1)))

theorem iterate30_correct (t : ℕ) (a : ℤ → Bool) (i : ℤ) :
    (iterate30 t i).run a = (step30^[t] a) i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [iterate30, Expr.run, Gate.eval, ih, Function.iterate_succ_apply', step30]

theorem iterate30_gate (t : ℕ) (a : ℤ → Bool) (i : ℤ) :
    MvPolynomial.eval (liftBit ∘ a) (iterate30 t i).poly =
      liftBit ((step30^[t] a) i) := by
  rw [correct, iterate30_correct]

theorem iterate30_multilinear (t : ℕ) (a : ℤ → Bool) (i : ℤ) :
    MvPolynomial.eval (liftBit ∘ a) (multilinearize (iterate30 t i).poly) =
      liftBit ((step30^[t] a) i) := by
  rw [multilinearize_eval, iterate30_gate]

end LeanGCT.Circuit
