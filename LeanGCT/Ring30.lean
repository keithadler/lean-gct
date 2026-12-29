module
public import LeanGCT.Timing
public import Mathlib.Data.ZMod.Basic

/-! Rule 30 hardware on a finite ring, as drawn by the viewer.

A ring of `n` cells behaves like the infinite line started from a row that
repeats every `n` cells. The viewer uses `n = 16`. -/

@[expose] public section
namespace LeanGCT.Circuit.Timing

/-- Register, OR output and XOR output of each cell on a ring of `n` cells. -/
inductive RingWire (n : ℕ) where
  | q (i : ZMod n)
  | o (i : ZMod n)
  | n (i : ZMod n)

/-- The netlist `ruleRing(n)` of the viewer. Indices wrap round modulo `n`. -/
def ringHardware30 (n : ℕ) : Netlist (RingWire n)
  | .q i => .reg (.n i)
  | .o i => .comb .or [.q i, .q (i+1)]
  | .n i => .comb .xor [.q (i-1), .o i]

def ringRank30 {n : ℕ} : RingWire n → ℕ
  | .q _ => 0
  | .o _ => 1
  | .n _ => 2

theorem ringHardware30_ranked (n : ℕ) : Ranked (ringHardware30 n) ringRank30 := by
  intro v op xs e
  cases v <;> simp only [ringHardware30, reduceCtorEq, Driver.comb.injEq] at e
  all_goals
    obtain ⟨-, rfl⟩ := e
    simp [ringRank30]

theorem ringHardware30_next (n : ℕ) (s : RingWire n → Bool)
    (h : step (ringHardware30 n) s = s) (i : ℤ) :
    s (.n i) = step30 (fun j => s (.q j)) i := by
  have ho : s (.o i) = (s (.q i) || s (.q (i+1))) := by
    conv_lhs => rw [← h]
    simp [step, ringHardware30, Op.eval]
  conv_lhs => rw [← h]
  simp [step, ringHardware30, Op.eval, step30, ho]

/-- With a period of at least three gate delays, the registers of the ring hold
generation `k` after `k` clock cycles. The infinite row starts as the ring's
registers repeated with period `n`. -/
theorem ringHardware30_correct (n D : ℕ) (hD : 2 ≤ D) (inp : ℕ → RingWire n → Bool)
    (s : RingWire n → Bool) (start : step (ringHardware30 n) s = s) (k : ℕ) (i : ℤ) :
    run (ringHardware30 n) D inp s k (.q i) = (step30^[k] fun j => s (.q j)) i := by
  have bound : ∀ v : RingWire n, ringRank30 v ≤ D := by
    intro v; cases v <;> simp only [ringRank30] <;> omega
  have settled : ∀ k, step (ringHardware30 n) (run (ringHardware30 n) D inp s k) =
      run (ringHardware30 n) D inp s k := by
    intro k
    cases k with
    | zero => exact start
    | succ k => exact cycle_settled _ _ (ringHardware30_ranked n) D bound _ _
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [run, cycle_source _ _ _ _ _ (by rintro ⟨op, xs, e⟩; simp [ringHardware30] at e)]
    simp only [edge, ringHardware30]
    rw [ringHardware30_next n _ (settled k), Function.iterate_succ_apply']
    congr 1
    funext j
    exact ih j

/-- After `k` steps a cell depends only on starting cells within distance `k`. -/
theorem step30_cone (k : ℕ) (a b : ℤ → Bool) (i : ℤ)
    (h : ∀ j, i - k ≤ j → j ≤ i + k → a j = b j) :
    step30^[k] a i = step30^[k] b i := by
  induction k generalizing i with
  | zero => exact h i (by simp) (by simp)
  | succ k ih =>
    push_cast at h
    simp only [Function.iterate_succ_apply', step30]
    rw [ih (i-1) (fun j _ _ => h j (by omega) (by omega)),
      ih i (fun j _ _ => h j (by omega) (by omega)),
      ih (i+1) (fun j _ _ => h j (by omega) (by omega))]

/-- The viewer's circuit: 16 cells, with only register 8 starting on. It agrees
with Rule 30 from a single cell on the infinite line until the ring closes up:
every cell through step 7, and the center cell through step 15. -/
theorem viewer30_single_seed (D : ℕ) (hD : 2 ≤ D) (inp : ℕ → RingWire 16 → Bool)
    (s : RingWire 16 → Bool) (start : step (ringHardware30 16) s = s)
    (seed : ∀ j, s (.q j) = decide (j = 8)) (k : ℕ) (i : ℤ)
    (lo : k ≤ i + 7) (hi : i + k ≤ 23) :
    run (ringHardware30 16) D inp s k (.q i) =
      (step30^[k] fun j => decide (j = 8)) i := by
  rw [ringHardware30_correct 16 D hD inp s start]
  apply step30_cone
  intro j h₁ h₂
  rw [seed]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    have h' : ((j - 8 : ℤ) : ZMod 16) = 0 := by
      push_cast
      rw [h]
      decide
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (j-8) 16).mp h'
    omega
  · rintro rfl
    rfl

end LeanGCT.Circuit.Timing
