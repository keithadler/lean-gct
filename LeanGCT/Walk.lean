module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Rings of letters whose windows all pass a test are closed walks in a finite graph.
Vertices are words of `l` letters below `A`, written as numbers below `A^l`. -/
@[expose] public section
namespace LeanGCT.Walk
open Finset

variable (A K : ℕ) (ok : ℕ → Bool)

/-- One application of the transfer matrix to a column. -/
def mul (f : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ a ∈ range A, if ok (A*u+a) then f ((A*u+a) % K) else 0

def unit (v u : ℕ) : ℕ := if u = v then 1 else 0

/-- The trace of the n-th power of the transfer matrix. -/
def trace (n : ℕ) : ℕ := ∑ v ∈ range K, (mul A K ok)^[n] (unit v) v

/-- The vertex reached after reading j letters. -/
def state (y : ℕ → ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | j+1 => (A * state y u j + y j) % K

variable {A K ok}

theorem state_shift (y : ℕ → ℕ) (u j : ℕ) :
    state A K y u (j+1) = state A K (fun i => y (i+1)) ((A*u + y 0) % K) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [state, ih, state]

theorem state_congr {y z : ℕ → ℕ} (u n : ℕ) (h : ∀ j < n, y j = z j) :
    state A K y u n = state A K z u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state, state, ih fun j hj => h j (by omega), h n (by omega)]

theorem state_lt (hK : 0 < K) (y : ℕ → ℕ) {u : ℕ} (hu : u < K) (j : ℕ) : state A K y u j < K := by
  cases j with
  | zero => exact hu
  | succ j => exact Nat.mod_lt _ hK

def word {n : ℕ} (a : Fin n → Fin A) (j : ℕ) : ℕ := if h : j < n then (a ⟨j,h⟩).val else 0

theorem power (f : ℕ → ℕ) (n u : ℕ) : (mul A K ok)^[n] f u =
    ∑ a : Fin n → Fin A, if ∀ j < n, ok (A * state A K (word a) u j + word a j) = true
      then f (state A K (word a) u n) else 0 := by
  induction n generalizing u with
  | zero => simp [state]
  | succ n ih =>
    rw [Function.iterate_succ_apply', mul, ← Fin.sum_univ_eq_sum_range
      (fun a => if ok (A*u+a) then (mul A K ok)^[n] f ((A*u+a) % K) else 0) A,
      ← (Fin.consEquiv fun _ => Fin A).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    have w0 (b : Fin n → Fin A) : word (Fin.cons a b : Fin (n+1) → Fin A) 0 = a.val := by
      simp [word]
    have ws (b : Fin n → Fin A) :
        (fun i => word (Fin.cons a b : Fin (n+1) → Fin A) (i+1)) = word b := by
      funext i
      by_cases h : i < n
      · simp only [word, h, Nat.add_lt_add_iff_right, dite_true]
        exact congrArg Fin.val (Fin.cons_succ (α := fun _ => Fin A) a b ⟨i,h⟩)
      · simp [word, h]
    by_cases h : ok (A*u+a) = true
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro b _
      change _ = if ∀ j < n+1, ok (A * state A K (word (Fin.cons a b : Fin (n+1) → Fin A)) u j +
        word (Fin.cons a b : Fin (n+1) → Fin A) j) = true then
          f (state A K (word (Fin.cons a b : Fin (n+1) → Fin A)) u (n+1)) else 0
      rw [state_shift, ws, w0]
      congr 1
      apply propext
      constructor
      · intro t j hj
        cases j with
        | zero => rw [w0]; exact h
        | succ j =>
          rw [state_shift, ws, w0, show word (Fin.cons a b : Fin (n+1) → Fin A) (j+1) = word b j
            from congrFun (ws b) j]
          exact t j (by omega)
      · intro t j hj
        have := t (j+1) (by omega)
        rwa [state_shift, ws, w0, show word (Fin.cons a b : Fin (n+1) → Fin A) (j+1) = word b j
            from congrFun (ws b) j] at this
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro b _
      apply ite_eq_right
      intro t
      apply h
      have := t 0 (by omega)
      change ok (A*u + word (Fin.cons a b : Fin (n+1) → Fin A) 0) = true at this
      rwa [w0] at this

/-! Rings. -/
variable {l : ℕ}

theorem state_near (y : ℕ → ℕ) (u v : ℕ) {j : ℕ} (hj : j ≤ l) :
    state A (A^l) y u j ≡ state A (A^l) y v j [MOD A^j] := by
  induction j with
  | zero => simp [Nat.modEq_one]
  | succ j ih =>
    have d : A^(j+1) ∣ A^l := pow_dvd_pow A hj
    have t := ((ih (by omega)).mul_left' A).add_right (y j)
    rw [← pow_succ'] at t
    exact ((Nat.mod_modEq _ _).of_dvd d).trans (t.trans ((Nat.mod_modEq _ _).of_dvd d).symm)

theorem state_forget (hA : 0 < A) (y : ℕ → ℕ) {u v : ℕ} (hu : u < A^l) (hv : v < A^l)
    {j : ℕ} (hj : l ≤ j) : state A (A^l) y u j = state A (A^l) y v j := by
  have hK : 0 < A^l := Nat.pow_pos hA
  induction j, hj using Nat.le_induction with
  | base =>
    have t := state_near (A := A) y u v (le_refl l)
    exact Nat.ModEq.eq_of_lt_of_lt t (state_lt hK y hu l) (state_lt hK y hv l)
  | succ j _ ih => rw [state, state, ih]

theorem state_add (y : ℕ → ℕ) (u i j : ℕ) :
    state A K y u (i+j) = state A K (fun k => y (i+k)) (state A K y u i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, state, ih, state]

variable {n : ℕ}

/-- The word of m letters ending at cell i, most recent letter first. -/
def window (m : ℕ) (y : ZMod n → Fin A) (i : ZMod n) : ℕ :=
  ∑ k ∈ range m, (y (i-k)).val * A^k

theorem window_succ (m : ℕ) (y : ZMod n → Fin A) (i : ZMod n) :
    window (m+1) y i = A * window m y (i-1) + (y i).val := by
  unfold window
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [show i - ((k+1:ℕ) : ZMod n) = i - 1 - k by push_cast; ring]
    ring
  · simp

theorem window_lt (m : ℕ) (y : ZMod n → Fin A) (i : ZMod n) : window m y i < A^m := by
  induction m generalizing i with
  | zero => simp [window]
  | succ m ih =>
    rw [window_succ, pow_succ']
    have := ih (i-1)
    have := (y i).isLt
    nlinarith

theorem window_mod (m : ℕ) (y : ZMod n → Fin A) (i : ZMod n) :
    window (m+1) y i % A^m = window m y i := by
  rw [window, Finset.sum_range_succ, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (window_lt m y i)

def around (y : ZMod n → Fin A) (j : ℕ) : ℕ := (y (j : ZMod n)).val

theorem state_window (y : ZMod n → Fin A) (j : ℕ) :
    state A (A^l) (around y) (window l y (-1)) j = window l y ((j : ZMod n) - 1) := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    rw [state, ih, around, ← window_succ, window_mod]
    congr 1
    push_cast
    ring

theorem closed_iff [NeZero n] (hA : 0 < A) (y : ZMod n → Fin A) {u : ℕ} (hu : u < A^l) :
    state A (A^l) (around y) u n = u ↔ u = window l y (-1) := by
  constructor
  · intro h
    have shift : (fun k => around y (n+k)) = around y := by
      funext k
      simp [around]
    have many (m : ℕ) : state A (A^l) (around y) u (n*m) = u := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ, Nat.add_comm, state_add, h, shift, ih]
    have t := state_forget hA (around y) hu (window_lt l y (-1))
      (j := n*l) (Nat.le_mul_of_pos_left l (Nat.pos_of_ne_zero (NeZero.ne n)))
    rw [many, state_window] at t
    simpa using t
  · rintro rfl
    rw [state_window]
    simp

/-- Good rings of any positive length are counted by a trace. -/
theorem trace_count (hA : 0 < A) (ok : ℕ → Bool) (n : ℕ) [NeZero n] :
    trace A (A^l) ok n =
      (univ.filter fun y : ZMod n → Fin A => ∀ i, ok (window (l+1) y i) = true).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by have := NeZero.ne n; omega⟩
  unfold trace
  simp_rw [power]
  rw [Finset.sum_comm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  let y : ZMod (m+1) → Fin A := a
  have same : ∀ j < m+1, word a j = around y j := by
    intro j hj
    rw [word, dite_eq_left hj, around]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hj).symm
  have st (u : ℕ) {j : ℕ} (hj : j ≤ m+1) :
      state A (A^l) (word a) u j = state A (A^l) (around y) u j :=
    state_congr u j fun i hi => same i (by omega)
  have ends (u : ℕ) (hu : u < A^l) :
      state A (A^l) (word a) u (m+1) = u ↔ u = window l y (-1) := by
    rw [st u le_rfl]
    exact closed_iff hA y hu
  rw [Finset.sum_eq_single_of_mem (window l y (-1)) (mem_range.mpr (window_lt l y (-1)))]
  · have e := (ends _ (window_lt l y (-1))).mpr rfl
    rw [e, unit, ite_eq_left rfl]
    congr 1
    apply propext
    have step (j : ℕ) (hj : j < m+1) :
        A * state A (A^l) (word a) (window l y (-1)) j + word a j = window (l+1) y (j : ZMod (m+1)) := by
      rw [st _ hj.le, state_window, same j hj, window_succ]
      rfl
    constructor
    · intro t i
      have := t i.val (ZMod.val_lt i)
      rw [step _ (ZMod.val_lt i), ZMod.natCast_zmod_val] at this
      exact this
    · intro t j hj
      rw [step j hj]
      exact t _
  · intro u hu hne
    rw [unit, ite_eq_right fun h => hne ((ends u (mem_range.mp hu)).mp h)]
    simp

end LeanGCT.Walk
