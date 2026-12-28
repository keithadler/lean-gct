module
public import LeanGCT.Rule30

/-! Clocked netlists with one unit of delay per gate.

If the clock period exceeds the longest combinational path, every wire settles
before the next edge, whatever glitches occurred on the way. -/

@[expose] public section
namespace LeanGCT.Circuit.Timing

inductive Op where
  | and | nand | or | nor | xor | xnor | not | buff
  deriving Repr, DecidableEq

def Op.eval (op : Op) (xs : List Bool) : Bool :=
  match op with
  | .and => xs.all id
  | .nand => !xs.all id
  | .or => xs.any id
  | .nor => !xs.any id
  | .xor => xs.foldr Bool.xor false
  | .xnor => !xs.foldr Bool.xor false
  | .not => !xs.headD false
  | .buff => xs.headD false

/-- What drives a wire: the outside world, a register with data input `d`, or a gate. -/
inductive Driver (V : Type) where
  | input
  | reg (d : V)
  | comb (op : Op) (xs : List V)

abbrev Netlist (V : Type) := V → Driver V

variable {V : Type}

/-- One gate delay. Every gate reads the previous values of its inputs. -/
def step (c : Netlist V) (s : V → Bool) (v : V) : Bool :=
  match c v with
  | .comb op xs => op.eval (xs.map s)
  | _ => s v

/-- The gate delay that contains a clock edge: inputs change and registers load. -/
def edge (c : Netlist V) (inp s : V → Bool) (v : V) : Bool :=
  match c v with
  | .input => inp v
  | .reg d => s d
  | .comb op xs => op.eval (xs.map s)

/-- A clock edge followed by `D` further gate delays. -/
def cycle (c : Netlist V) (D : ℕ) (inp s : V → Bool) : V → Bool :=
  (step c)^[D] (edge c inp s)

/-- State at the end of cycle `k`, with a possibly different input each cycle. -/
def run (c : Netlist V) (D : ℕ) (inp : ℕ → V → Bool) (s : V → Bool) : ℕ → V → Bool
  | 0 => s
  | k+1 => cycle c D (inp k) (run c D inp s k)

/-- `rank` bounds the longest combinational path into each wire. -/
def Ranked (c : Netlist V) (rank : V → ℕ) : Prop :=
  ∀ v op xs, c v = .comb op xs → 0 < rank v ∧ ∀ u ∈ xs, rank u < rank v

def IsGate (c : Netlist V) (v : V) : Prop := ∃ op xs, c v = .comb op xs

theorem step_source (c : Netlist V) (s : V → Bool) (v : V) (h : ¬ IsGate c v) :
    step c s v = s v := by
  unfold step
  split
  · next op xs e => exact (h ⟨op, xs, e⟩).elim
  · rfl

theorem iterate_source (c : Netlist V) (s : V → Bool) (v : V) (h : ¬ IsGate c v) (t : ℕ) :
    (step c)^[t] s v = s v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', step_source c _ v h, ih]

/-- Two settling waves with the same inputs and registers agree on every wire
whose longest path has had time to propagate. Their starting values, periods
and glitches do not matter. -/
theorem waves_agree (c : Netlist V) (rank : V → ℕ) (hr : Ranked c rank)
    (a b : V → Bool) (src : ∀ v, ¬ IsGate c v → a v = b v) (v : V) (t u : ℕ)
    (ht : rank v ≤ t) (hu : rank v ≤ u) :
    (step c)^[t] a v = (step c)^[u] b v := by
  induction t generalizing v u with
  | zero =>
    have hv : ¬ IsGate c v := fun ⟨op, xs, e⟩ => by have := (hr v op xs e).1; omega
    rw [iterate_source c a v hv, iterate_source c b v hv, src v hv]
  | succ t ih =>
    by_cases hv : IsGate c v
    · obtain ⟨op, xs, e⟩ := hv
      obtain ⟨pos, below⟩ := hr v op xs e
      obtain ⟨u, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [step, e]
      congr 1
      apply List.map_congr_left
      intro x hx
      have := below x hx
      exact ih x u (by omega) (by omega)
    · rw [iterate_source c a v hv, iterate_source c b v hv, src v hv]

/-- After an edge and at least one longest path of delay, nothing changes again. -/
theorem cycle_settled (c : Netlist V) (rank : V → ℕ) (hr : Ranked c rank) (D : ℕ)
    (hD : ∀ v, rank v ≤ D) (inp s : V → Bool) :
    step c (cycle c D inp s) = cycle c D inp s := by
  funext v
  unfold cycle
  rw [← Function.iterate_succ_apply' (step c)]
  exact waves_agree c rank hr _ _ (fun _ _ => rfl) v _ _ ((hD v).trans D.le_succ) (hD v)

/-- Inputs and registers hold their edge values for the whole cycle. -/
theorem cycle_source (c : Netlist V) (D : ℕ) (inp s : V → Bool) (v : V) (h : ¬ IsGate c v) :
    cycle c D inp s v = edge c inp s v :=
  iterate_source c _ v h D

/-- Any two clock periods longer than the longest path give the same machine. -/
theorem run_period (c : Netlist V) (rank : V → ℕ) (hr : Ranked c rank) (D E : ℕ)
    (hD : ∀ v, rank v ≤ D) (hE : ∀ v, rank v ≤ E) (inp : ℕ → V → Bool) (s : V → Bool) (k : ℕ) :
    run c D inp s k = run c E inp s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    simp only [run, ih, cycle]
    exact waves_agree c rank hr _ _ (fun _ _ => rfl) v _ _ (hD v) (hE v)

/-- Five inverters in a loop have no settled state, so the ring oscillates. -/
def ring : Netlist (Fin 5) := fun i => .comb .not [i - 1]

theorem ring_never_settles : ∀ s : Fin 5 → Bool, step ring s ≠ s := by decide

/-! ### Rule 30 as clocked hardware -/

/-- Register, OR output and XOR output of each cell. -/
inductive Wire where
  | q (i : ℤ)
  | o (i : ℤ)
  | n (i : ℤ)

def hardware30 : Netlist Wire
  | .q i => .reg (.n i)
  | .o i => .comb .or [.q i, .q (i+1)]
  | .n i => .comb .xor [.q (i-1), .o i]

def rank30 : Wire → ℕ
  | .q _ => 0
  | .o _ => 1
  | .n _ => 2

theorem hardware30_ranked : Ranked hardware30 rank30 := by
  intro v op xs e
  cases v <;> simp only [hardware30, reduceCtorEq, Driver.comb.injEq] at e
  all_goals
    obtain ⟨-, rfl⟩ := e
    simp [rank30]

theorem hardware30_next (s : Wire → Bool) (h : step hardware30 s = s) (i : ℤ) :
    s (.n i) = step30 (fun j => s (.q j)) i := by
  have ho : s (.o i) = (s (.q i) || s (.q (i+1))) := by
    conv_lhs => rw [← h]
    simp [step, hardware30, Op.eval]
  conv_lhs => rw [← h]
  simp [step, hardware30, Op.eval, step30, ho]

/-- With a period of at least three gate delays, the registers of the Rule 30
circuit hold generation `k` after `k` clock cycles. -/
theorem hardware30_correct (D : ℕ) (hD : 2 ≤ D) (inp : ℕ → Wire → Bool) (s : Wire → Bool)
    (start : step hardware30 s = s) (k : ℕ) (i : ℤ) :
    run hardware30 D inp s k (.q i) = (step30^[k] fun j => s (.q j)) i := by
  have bound : ∀ v, rank30 v ≤ D := by intro v; cases v <;> simp only [rank30] <;> omega
  have settled : ∀ k, step hardware30 (run hardware30 D inp s k) = run hardware30 D inp s k := by
    intro k
    cases k with
    | zero => exact start
    | succ k => exact cycle_settled _ _ hardware30_ranked D bound _ _
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [run, cycle_source _ _ _ _ _ (by rintro ⟨op, xs, e⟩; simp [hardware30] at e)]
    simp only [edge, hardware30]
    rw [hardware30_next _ (settled k), Function.iterate_succ_apply']
    congr 1
    funext j
    exact ih j

/-! ### When the Rule 30 circuit glitches

The XOR gate hears from the left register after one delay and from the OR gate
after two. It pulses exactly when both messages change. -/

/-- The XOR output of cell `i` changes one delay after the edge and changes back. -/
def Glitch30 (inp s : Wire → Bool) (i : ℤ) : Prop :=
  let w := edge hardware30 inp s
  step hardware30 w (.n i) ≠ w (.n i) ∧
    step hardware30 (step hardware30 w) (.n i) ≠ step hardware30 w (.n i)

/-- The same condition as a function of the five registers around the cell. -/
def glitchWindow (a b c d e : Bool) : Bool :=
  ((a ^^ (b || c)) != b) && (((b ^^ (c || d)) || (c ^^ (d || e))) != (c || d))

theorem glitch30_iff (inp s : Wire → Bool) (h : step hardware30 s = s) (i : ℤ) :
    Glitch30 inp s i ↔
      glitchWindow (s (.q (i-2))) (s (.q (i-1))) (s (.q i)) (s (.q (i+1))) (s (.q (i+2))) := by
  have ho (j : ℤ) : s (.o j) = (s (.q j) || s (.q (j+1))) := by
    conv_lhs => rw [← h]
    simp [step, hardware30, Op.eval]
  have hn := hardware30_next s h
  have e1 : i - 1 - 1 = i - 2 := by ring
  have e2 : i - 1 + 1 = i := by ring
  have e3 : i + 1 - 1 = i := by ring
  have e4 : i + 1 + 1 = i + 2 := by ring
  simp only [Glitch30, glitchWindow, step, edge, hardware30, Op.eval, List.map, List.foldr,
    List.any, id, hn, step30, ho, e1, e2, e3, e4]
  generalize s (.q (i-2)) = a
  generalize s (.q (i-1)) = b
  generalize s (.q i) = c
  generalize s (.q (i+1)) = d
  generalize s (.q (i+2)) = e
  revert a b c d e
  decide

/-- Six of the 32 windows glitch, so the rate is 3/16 on uniformly random rows. -/
theorem glitchWindow_count :
    (Finset.univ.filter fun x : Bool × Bool × Bool × Bool × Bool =>
      glitchWindow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).card = 6 := by decide

end LeanGCT.Circuit.Timing
