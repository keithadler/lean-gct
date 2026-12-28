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


/-- Inputs strictly left of the dependency cone cannot affect the output. -/
theorem step30_suffix (t : ℕ) (a b : ℤ → Bool) (i : ℤ)
    (h : ∀ j, i - (t : ℤ) ≤ j → a j = b j) :
    (step30^[t] a) i = (step30^[t] b) i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    simp only [Function.iterate_succ_apply', step30]
    rw [ih (i-1) (fun j hj => h j (by omega)), ih i (fun j hj => h j (by omega)),
      ih (i+1) (fun j hj => h j (by omega))]

/-- The leftmost bit occurs as a single XOR, at every depth. -/
theorem step30_left_flip (t : ℕ) (a b : ℤ → Bool) (i : ℤ)
    (flip : b (i - t) = !(a (i - t)))
    (same : ∀ j, i - (t : ℤ) < j → b j = a j) :
    (step30^[t] b) i = !((step30^[t] a) i) := by
  induction t generalizing i with
  | zero => simpa using flip
  | succ t ih =>
    simp only [Function.iterate_succ_apply', step30]
    rw [ih (i-1) (by rw [show i - 1 - (t : ℤ) = i - ↑(t+1 : ℕ) by omega]; exact flip)
      (fun j hj => same j (by omega)),
      step30_suffix t b a i (fun j hj => same j (by omega)),
      step30_suffix t b a (i+1) (fun j hj => same j (by omega))]
    simp

/-- The two selected initial cells are at positions 0 and 1. -/
def centerTable (t : ℕ) (a : ℤ → Bool) (x y : Bool) : Bool :=
  (step30^[t] (fun j => if j = 0 then x else if j = 1 then y else a j)) 0

/-- A single background involution complements all four corners together. -/
theorem centerTable_complement (t : ℕ) (ht : 0 < t) (a : ℤ → Bool) :
    centerTable t (fun j => if j = -(t : ℤ) then !(a j) else a j) =
      fun x y => !(centerTable t a x y) := by
  funext x y
  unfold centerTable
  apply step30_left_flip
  · simp [show -(t : ℤ) ≠ 0 by omega, show -(t : ℤ) ≠ 1 by omega]
  · intro j hj
    simp [show j ≠ -(t : ℤ) by omega]

/-- Exact equality of counts on any finite set closed under flipping the
leftmost bit, in particular all Boolean backgrounds in the cone. -/
theorem centerTable_counts (t : ℕ) (ht : 0 < t) (s : Finset (ℤ → Bool))
    (closed : ∀ a ∈ s, (fun j => if j = -(t : ℤ) then !(a j) else a j) ∈ s)
    (f : Bool → Bool → Bool) :
    (s.filter (fun a => centerTable t a = f)).card =
    (s.filter (fun a => centerTable t a = fun x y => !(f x y))).card := by
  let flip := fun (a : ℤ → Bool) (j : ℤ) => if j = -(t : ℤ) then !(a j) else a j
  have inv : Function.Involutive flip := by
    intro a
    funext j
    by_cases h : j = -(t : ℤ) <;> simp [flip, h]
  apply Finset.card_bij (fun a _ => flip a)
  · intro a ha
    obtain ⟨hs, hf⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨closed a hs, (centerTable_complement t ht a).trans (by rw [hf])⟩
  · exact fun _ _ _ _ h => inv.injective h
  · intro a ha
    obtain ⟨hs, hf⟩ := Finset.mem_filter.mp ha
    refine ⟨flip a, Finset.mem_filter.mpr ⟨closed a hs, ?_⟩, inv a⟩
    exact (centerTable_complement t ht a).trans (by funext x y; simp [hf])

end LeanGCT.Circuit
