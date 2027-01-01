module
public import LeanGCT.Walk

/-! Growth bounds and residues for traces, and a checker that Lean's kernel can run. -/
@[expose] public section
namespace LeanGCT.Walk
open Finset

variable {A K : ℕ} {ok : ℕ → Bool}

theorem mul_congr (hK : 0 < K) {f g : ℕ → ℕ} (h : ∀ u < K, f u = g u) (u : ℕ) :
    mul A K ok f u = mul A K ok g u := by
  unfold mul
  exact Finset.sum_congr rfl fun a _ => by rw [h _ (Nat.mod_lt _ hK)]

theorem mul_mono (hK : 0 < K) {f g : ℕ → ℕ} (h : ∀ u < K, f u ≤ g u) (u : ℕ) :
    mul A K ok f u ≤ mul A K ok g u := by
  unfold mul
  apply Finset.sum_le_sum
  intro a _
  split
  · exact h _ (Nat.mod_lt _ hK)
  · exact le_rfl

theorem iter_mono (hK : 0 < K) {f g : ℕ → ℕ} (h : ∀ u < K, f u ≤ g u) (n : ℕ) :
    ∀ u < K, (mul A K ok)^[n] f u ≤ (mul A K ok)^[n] g u := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fun u _ => mul_mono hK h u) u hu

theorem iter_scale (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (mul A K ok)^[n] (fun u => c * f u) = fun u => c * (mul A K ok)^[n] f u := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : mul A K ok (fun u => c * f u) = fun u => c * mul A K ok f u := by
      funext u
      simp [mul, Finset.mul_sum]
    rw [Function.iterate_succ_apply, e, ih, Function.iterate_succ_apply]

theorem iter_sum (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (mul A K ok)^[n] (fun u => ∑ v ∈ s, f v u) = fun u => ∑ v ∈ s, (mul A K ok)^[n] (f v) u := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : mul A K ok (fun u => ∑ v ∈ s, f v u) = fun u => ∑ v ∈ s, mul A K ok (f v) u := by
      funext u
      unfold mul
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp
    rw [Function.iterate_succ_apply, e, ih]
    rfl

theorem sum_modEq {m : ℕ} (s : Finset ℕ) {f g : ℕ → ℕ} (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  rw [Nat.ModEq, Finset.sum_nat_mod, Finset.sum_nat_mod (f := g)]
  exact congrArg (· % m) (Finset.sum_congr rfl h)

theorem iter_mod (hK : 0 < K) {m : ℕ} {f g : ℕ → ℕ} (h : ∀ u < K, f u ≡ g u [MOD m]) (n : ℕ) :
    ∀ u < K, (mul A K ok)^[n] f u ≡ (mul A K ok)^[n] g u [MOD m] := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih (fun u _ => ?_) u hu
    unfold mul
    apply sum_modEq
    intro a _
    split
    · exact h _ (Nat.mod_lt _ hK)
    · rfl

theorem entry_le (hK : 0 < K) (v n : ℕ) : ∀ u < K, (mul A K ok)^[n] (unit v) u ≤ A^n := by
  induction n with
  | zero => intro u _; simp only [Function.iterate_zero, id, unit, pow_zero]; split <;> omega
  | succ n ih =>
    intro u _
    rw [Function.iterate_succ_apply', mul, pow_succ']
    calc _ ≤ ∑ _a ∈ range A, A^n := Finset.sum_le_sum fun a _ => by
          split
          · exact ih _ (Nat.mod_lt _ hK)
          · exact Nat.zero_le _
      _ = A * A^n := by simp

/-! Bounds that repeat with period C. -/

theorem low (hK : 0 < K) {v g C : ℕ} (hv : v < K) (h : g ≤ (mul A K ok)^[C] (unit v) v)
    (i j : ℕ) : g^j * (mul A K ok)^[i] (unit v) v ≤ trace A K ok (i+C*j) := by
  have main : g^j * (mul A K ok)^[i] (unit v) v ≤ (mul A K ok)^[i+C*j] (unit v) v := by
    induction j with
    | zero => simp
    | succ j ih =>
      have d : ∀ u < K, g * unit v u ≤ (mul A K ok)^[C] (unit v) u := by
        intro u _
        by_cases e : u = v
        · subst e; simpa [unit] using h
        · simp [unit, e]
      have t := iter_mono (ok := ok) (A := A) hK d (i+C*j) v hv
      rw [iter_scale, ← Function.iterate_add_apply, Nat.add_assoc, ← Nat.mul_succ] at t
      calc _ = g * (g^j * (mul A K ok)^[i] (unit v) v) := by ring
        _ ≤ g * (mul A K ok)^[i+C*j] (unit v) v := Nat.mul_le_mul_left _ ih
        _ ≤ _ := t
  exact main.trans (Finset.single_le_sum (f := fun v => (mul A K ok)^[i+C*j] (unit v) v)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hv))

theorem high (hK : 0 < K) {w x : ℕ → ℕ} {g C : ℕ} (pos : ∀ u < K, 0 < w u)
    (h : ∀ u < K, (mul A K ok)^[C] w u ≤ g * w u) (i j : ℕ)
    (hx : ∀ u < K, (mul A K ok)^[i] w u ≤ w u * x u) :
    trace A K ok (i+C*j) ≤ g^j * ∑ u ∈ range K, x u := by
  have grow : ∀ u < K, (mul A K ok)^[i+C*j] w u ≤ g^j * (mul A K ok)^[i] w u := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro u hu
      have t := iter_mono (ok := ok) (A := A) hK h (i+C*j) u hu
      rw [iter_scale, ← Function.iterate_add_apply, Nat.add_assoc, ← Nat.mul_succ] at t
      calc _ ≤ _ := t
        _ ≤ g * (g^j * (mul A K ok)^[i] w u) := Nat.mul_le_mul_left _ (ih u hu)
        _ = g^(j+1) * (mul A K ok)^[i] w u := by ring
  rw [trace, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  rw [mem_range] at hu
  have d : ∀ z < K, w u * unit u z ≤ w z := by
    intro z _
    unfold unit
    split
    · subst z; simp
    · simp
  have t := iter_mono (ok := ok) (A := A) hK d (i+C*j) u hu
  rw [iter_scale] at t
  apply Nat.le_of_mul_le_mul_left _ (pos u hu)
  calc _ ≤ _ := t
    _ ≤ _ := grow u hu
    _ ≤ g^j * (w u * x u) := Nat.mul_le_mul_left _ (hx u hu)
    _ = _ := by ring

theorem cycle (hK : 0 < K) {m N C : ℕ}
    (h : ∀ v < K, ∀ u < K, (mul A K ok)^[N+C] (unit v) u ≡ (mul A K ok)^[N] (unit v) u [MOD m])
    (i j : ℕ) : trace A K ok (N+i+C*j) ≡ trace A K ok (N+i) [MOD m] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Nat.ModEq.trans ?_ ih
    unfold trace
    apply sum_modEq
    intro v hv
    rw [mem_range] at hv
    have t := iter_mod (ok := ok) (A := A) hK (h v hv) (i+C*j) v hv
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at t
    rw [show N+i+C*(j+1) = i+C*j+(N+C) by ring, show N+i+C*j = i+C*j+N by ring]
    exact t

/-! Columns as lists. -/

def tab (n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range n).map f

theorem tab_add (m n : ℕ) (f : ℕ → ℕ) : tab (m+n) f = tab m f ++ tab n fun i => f (m+i) := by
  simp [tab, List.range_add, Function.comp_def]

theorem tab_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

@[simp] theorem tab_length (n : ℕ) (f : ℕ → ℕ) : (tab n f).length = n := by simp [tab]

theorem tab_sum (n : ℕ) (f : ℕ → ℕ) : (tab n f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tab_add, List.sum_append, ih, Finset.sum_range_succ]; simp [tab]

/-! The definitions below use recursors directly. Lean's kernel then evaluates them
about six times faster than the compiled form of structural recursion. -/

/-- Add the entries selected by a list of bits. -/
noncomputable def dot (ms : List Bool) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun b _ ih V =>
    List.rec 0 (fun x xs _ => Bool.rec (ih xs) (Nat.add x (ih xs)) b) V) ms

/-- Pair each row of bits with a group of entries, going round the groups in order. -/
noncomputable def rounds (rows : List (List Bool)) : List (List ℕ) → List (List ℕ) → List ℕ :=
  List.rec (fun _ _ => []) (fun r _ ih G G0 =>
    List.rec (List.rec [] (fun g gs _ => dot r g :: ih gs G0) G0)
      (fun g gs _ => dot r g :: ih gs G0) G) rows

noncomputable def cut (A k : ℕ) : List ℕ → List (List ℕ) :=
  Nat.rec (fun _ => []) (fun _ ih V => List.take A V :: ih (List.drop A V)) k

noncomputable def step (A Q : ℕ) (rows : List (List Bool)) (V : List ℕ) : List ℕ :=
  (fun G => rounds rows G G) (cut A Q V)

def mask (A K : ℕ) (ok : ℕ → Bool) : List (List Bool) :=
  (List.range K).map fun u => (List.range A).map fun a => ok (A*u+a)

theorem dot_map (l : List ℕ) (b : ℕ → Bool) (f : ℕ → ℕ) :
    dot (l.map b) (l.map f) = (l.map fun i => if b i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change Bool.rec (motive := fun _ => ℕ) (dot (l.map b) (l.map f)) (f i + dot (l.map b) (l.map f)) (b i) = _
    rw [ih, List.map_cons, List.sum_cons]
    cases b i <;> simp

theorem cut_tab (A Q : ℕ) (f : ℕ → ℕ) :
    cut A Q (tab (A*Q) f) = (List.range Q).map fun q => tab A fun a => f (A*q+a) := by
  induction Q generalizing f with
  | zero => rfl
  | succ Q ih =>
    change List.take A _ :: cut A Q (List.drop A _) = _
    rw [show A*(Q+1) = A + A*Q by ring, tab_add, List.take_left' (tab_length _ _),
      List.drop_left' (tab_length _ _), ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro q _
      apply tab_congr
      intro a _
      congr 1
      rw [Nat.mul_succ]
      ring

theorem rounds_eq {Q : ℕ} (hQ : 0 < Q) (row : ℕ → List Bool) (g : ℕ → List ℕ) (n : ℕ) :
    ∀ u j, j ≤ Q → u % Q = j % Q →
      rounds ((List.range' u n).map row) ((List.range' j (Q-j)).map g) ((List.range' 0 Q).map g) =
        (List.range' u n).map fun i => dot (row i) (g (i % Q)) := by
  induction n with
  | zero => intro u j _ _; rfl
  | succ n ih =>
    intro u j hj e
    rw [List.range'_succ]
    rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · rw [show Q-j = (Q-(j+1))+1 by omega, List.range'_succ]
      change dot (row u) (g j) :: rounds _ _ _ = _
      rw [ih (u+1) (j+1) lt (by rw [Nat.add_mod, e, ← Nat.add_mod]), List.map_cons, e,
        Nat.mod_eq_of_lt lt]
    · obtain ⟨p, rfl⟩ : ∃ p, j = p+1 := ⟨j-1, by omega⟩
      rw [Nat.sub_self]
      have t := ih (u+1) 1 (by omega) (by rw [Nat.add_mod, e, ← Nat.add_mod]; simp)
      rw [show p+1-1 = p by omega] at t
      have z : List.range' 0 (p+1) = 0 :: List.range' 1 p := by rw [List.range'_succ]
      rw [z] at t ⊢
      change dot (row u) (g 0) :: rounds _ _ _ = _
      rw [t, List.map_cons, e, Nat.mod_self]

theorem step_eq (A Q : ℕ) (hQ : 0 < Q) (ok : ℕ → Bool) (f : ℕ → ℕ) :
    step A Q (mask A (A*Q) ok) (tab (A*Q) f) = tab (A*Q) (mul A (A*Q) ok f) := by
  have t := rounds_eq hQ (fun u => (List.range A).map fun a => ok (A*u+a))
    (fun q => tab A fun a => f (A*q+a)) (A*Q) 0 0 (by omega) rfl
  rw [Nat.sub_zero, ← List.range_eq_range', ← List.range_eq_range'] at t
  change rounds (mask A (A*Q) ok) _ _ = _
  rw [cut_tab]
  refine t.trans (List.map_congr_left fun u _ => ?_)
  rw [tab, dot_map, ← tab, tab_sum, mul]
  apply Finset.sum_congr rfl
  intro a ha
  have e : (A*u+a) % (A*Q) = A*(u%Q)+a := by
    have la := mem_range.mp ha
    have h : A*(u%Q)+a < A*Q := by
      have := Nat.mod_lt u hQ
      calc _ < A*(u%Q)+A := by omega
        _ = A*(u%Q+1) := by ring
        _ ≤ A*Q := Nat.mul_le_mul_left _ this
    conv_lhs => rw [← Nat.div_add_mod u Q]
    rw [show A*(Q*(u/Q)+u%Q)+a = A*(u%Q)+a + A*Q*(u/Q) by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h]
  rw [e]

/-! Evaluate list entries before passing them on. -/
noncomputable def force {β : Type} (l : List ℕ) : (List ℕ → β) → β :=
  List.rec (fun k => k []) (fun x _ ih k =>
    Bool.rec (ih fun l => k (x :: l)) (ih fun l => k (x :: l)) (Nat.beq x 0)) l

theorem force_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : force l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => β) (force xs fun l => k (x :: l)) (force xs fun l => k (x :: l)) (Nat.beq x 0) = _
    rw [ih]
    cases Nat.beq x 0 <;> rfl

noncomputable def forceB {β : Type} (l : List Bool) : (List Bool → β) → β :=
  List.rec (fun k => k []) (fun x _ ih k =>
    Bool.rec (ih fun l => k (false :: l)) (ih fun l => k (true :: l)) x) l

theorem forceB_eq {β : Type} (l : List Bool) (k : List Bool → β) : forceB l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => β) (forceB xs fun l => k (false :: l)) (forceB xs fun l => k (true :: l)) x = _
    rw [ih, ih]
    cases x <;> rfl

noncomputable def forceBB {β : Type} (l : List (List Bool)) : (List (List Bool) → β) → β :=
  List.rec (fun k => k []) (fun x _ ih k => forceB x fun x => ih fun l => k (x :: l)) l

theorem forceBB_eq {β : Type} (l : List (List Bool)) (k : List (List Bool) → β) :
    forceBB l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change forceB x (fun x => forceBB xs fun l => k (x :: l)) = _
    rw [forceB_eq, ih]

/-- Test P at the first k+1 iterates, numbered from n. -/
noncomputable def walk (A Q : ℕ) (m : List (List Bool)) (P : ℕ → List ℕ → Bool) (k : ℕ) :
    ℕ → List ℕ → Bool :=
  Nat.rec (fun n V => P n V) (fun _ ih n V =>
    Bool.rec false (force (step A Q m V) (ih (Nat.succ n))) (P n V)) k

theorem walk_spec {Q : ℕ} (hQ : 0 < Q) {P : ℕ → List ℕ → Bool} {k n : ℕ} {f : ℕ → ℕ}
    (h : walk A Q (mask A (A*Q) ok) P k n (tab (A*Q) f) = true) :
    ∀ i ≤ k, P (n+i) (tab (A*Q) ((mul A (A*Q) ok)^[i] f)) = true := by
  induction k generalizing n f with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            exact h
  | succ k ih =>
    change Bool.rec (motive := fun _ => Bool) false (force _ (walk A Q _ P k (n+1))) (P n _) = true at h
    rw [force_eq, step_eq A Q hQ] at h
    cases hP : P n (tab (A*Q) f) with
    | false => rw [hP] at h; exact absurd h (by simp)
    | true =>
      rw [hP] at h
      intro i hi
      cases i with
      | zero => exact hP
      | succ i =>
        have := ih h i (by omega)
        rwa [show n+1+i = n+(i+1) by ring, ← Function.iterate_succ_apply] at this

/-- Follow two matrices at once. -/
noncomputable def walk2 (A Q : ℕ) (m m' : List (List Bool)) (P : ℕ → List ℕ → List ℕ → Bool)
    (k : ℕ) : ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (fun n V W => P n V W) (fun _ ih n V W =>
    Bool.rec false (force (step A Q m V) fun V => force (step A Q m' W) fun W =>
      ih (Nat.succ n) V W) (P n V W)) k

theorem walk2_spec {Q : ℕ} (hQ : 0 < Q) {ok' : ℕ → Bool} {P : ℕ → List ℕ → List ℕ → Bool}
    {k n : ℕ} {f g : ℕ → ℕ}
    (h : walk2 A Q (mask A (A*Q) ok) (mask A (A*Q) ok') P k n (tab (A*Q) f) (tab (A*Q) g) = true) :
    ∀ i ≤ k, P (n+i) (tab (A*Q) ((mul A (A*Q) ok)^[i] f))
      (tab (A*Q) ((mul A (A*Q) ok')^[i] g)) = true := by
  induction k generalizing n f g with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            exact h
  | succ k ih =>
    change Bool.rec (motive := fun _ => Bool) false
      (force _ fun V => force _ fun W => walk2 A Q _ _ P k (n+1) V W) (P n _ _) = true at h
    rw [force_eq, force_eq, step_eq _ _ hQ, step_eq _ _ hQ] at h
    cases hP : P n (tab (A*Q) f) (tab (A*Q) g) with
    | false => rw [hP] at h; exact absurd h (by simp)
    | true =>
      rw [hP] at h
      intro i hi
      cases i with
      | zero => exact hP
      | succ i =>
        have := ih h i (by omega)
        rwa [show n+1+i = n+(i+1) by ring] at this

/-! Several columns in one: entry v sits in the v-th block of b bits. -/

def digit (b v x : ℕ) : ℕ := (x >>> (b*v)) % 2^b

theorem digit_sum (b : ℕ) (e : ℕ → ℕ) (he : ∀ v, e v < 2^b) {v n : ℕ} (hv : v < n) :
    digit b v (∑ k ∈ range n, 2^(b*k) * e k) = e v := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow]
  induction n generalizing e v with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have q : ∑ k ∈ range n, 2^(b*(k+1)) * e (k+1) = 2^b * ∑ k ∈ range n, 2^(b*k) * e (k+1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.mul_succ, pow_add]; ring
    rw [q]
    cases v with
    | zero => simp [Nat.mod_eq_of_lt (he 0)]
    | succ v =>
      rw [Nat.mul_succ, Nat.add_comm (b*v), pow_add, ← Nat.div_div_eq_div_mul]
      have p : 0 < 2^b := Nat.pow_pos (by decide)
      rw [Nat.mul_zero, pow_zero, Nat.one_mul, Nat.mul_add_div p, Nat.div_eq_of_lt (he 0), Nat.add_zero]
      exact ih (fun k => e (k+1)) (fun k => he _) (by omega)

def start (K b : ℕ) : List ℕ := tab K fun u => 2^(b*u)

def packed (A K b : ℕ) (ok : ℕ → Bool) (n u : ℕ) : ℕ :=
  ∑ v ∈ range K, 2^(b*v) * (if v < K ∧ u < K then (mul A K ok)^[n] (unit v) u else 0)

theorem packed_eq (b n : ℕ) :
    tab K ((mul A K ok)^[n] fun u => 2^(b*u)) = tab K (packed A K b ok n) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rfl
  have e : ∀ u < K, 2^(b*u) = ∑ v ∈ range K, 2^(b*v) * unit v u := by
    intro u hu
    rw [Finset.sum_eq_single_of_mem u (mem_range.mpr hu)]
    · simp [unit]
    · intro v _ h
      simp [unit, h.symm]
  apply tab_congr
  intro u hu
  have a := iter_mono (ok := ok) (A := A) hK (fun u hu => (e u hu).le) n u hu
  have c := iter_mono (ok := ok) (A := A) hK (fun u hu => (e u hu).ge) n u hu
  rw [Nat.le_antisymm a c, iter_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [iter_scale]
  simp [mem_range.mp hv, hu]

theorem packed_digit {b n : ℕ} (hb : A^n < 2^b) {u v : ℕ} (hu : u < K) (hv : v < K) :
    digit b v (packed A K b ok n u) = (mul A K ok)^[n] (unit v) u := by
  rw [packed, digit_sum b _ _ hv]
  · simp [hu, hv]
  · intro z
    split
    · exact (entry_le (by omega) z n u hu).trans_lt hb
    · exact Nat.pow_pos (by decide)

noncomputable def diag (b v : ℕ) (l : List ℕ) : ℕ :=
  List.rec (fun _ => 0) (fun x _ ih v => Nat.add (digit b v x) (ih (Nat.succ v))) l v

theorem diag_tab (b k n : ℕ) (f : ℕ → ℕ) :
    diag b k (tab n f) = ∑ i ∈ range n, digit b (k+i) (f i) := by
  induction n generalizing k f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm, tab_add, Finset.sum_range_add]
    change digit b k (f 0) + diag b (k+1) (tab n fun i => f (1+i)) = _
    rw [ih]
    simp [Nat.add_assoc]

theorem diag_trace {b n : ℕ} (hb : A^n < 2^b) :
    diag b 0 (tab K (packed A K b ok n)) = trace A K ok n := by
  rw [diag_tab, trace]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Nat.zero_add, packed_digit hb (mem_range.mp hv) (mem_range.mp hv)]

theorem tab_get (n i : ℕ) (f : ℕ → ℕ) (h : i < n) : (tab n f).getD i 0 = f i := by
  simp [tab, h]

/-! Entries modulo 2^j, packed in blocks of b bits. A bitwise "and" reduces them all at once,
so the numbers stay short. -/

theorem and_split {b q r q' r' : ℕ} (h : r < 2^b) (h' : r' < 2^b) :
    (2^b*q+r) &&& (2^b*q'+r') = 2^b*(q &&& q') + (r &&& r') := by
  have t : r &&& r' < 2^b := lt_of_le_of_lt Nat.and_le_left h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h',
    Nat.testBit_two_pow_mul_add _ t]
  split <;> rw [Nat.testBit_and]

theorem and_blocks {b j : ℕ} (hj : j ≤ b) (n : ℕ) (x : ℕ → ℕ) (hx : ∀ v, x v < 2^b) :
    (∑ v ∈ range n, 2^(b*v) * x v) &&& (∑ v ∈ range n, 2^(b*v) * (2^j-1)) =
      ∑ v ∈ range n, 2^(b*v) * (x v % 2^j) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have q (y : ℕ → ℕ) : ∑ v ∈ range (n+1), 2^(b*v) * y v =
        2^b * (∑ v ∈ range n, 2^(b*v) * y (v+1)) + y 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by rw [Nat.mul_succ, pow_add]; ring
      · simp
    have l : 2^j-1 < 2^b := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hj
      have := Nat.pow_pos (n := j) (show 0 < 2 by decide)
      omega
    rw [q x, q fun _ => 2^j-1, q fun v => x v % 2^j, and_split (hx 0) l,
      ih (fun v => x (v+1)) (fun v => hx _), Nat.and_two_pow_sub_one_eq_mod]

def low2 (A K b j : ℕ) (ok : ℕ → Bool) (n u : ℕ) : ℕ :=
  ∑ v ∈ range K, 2^(b*v) * ((mul A K ok)^[n] (unit v) u % 2^j)

def blocks (K b j : ℕ) : ℕ := (tab K fun v => 2^(b*v) * (2^j-1)).sum

noncomputable def trim (L : ℕ) (V : List ℕ) : List ℕ := V.map fun x => Nat.land x L

theorem trim_step {q Q j : ℕ} (hQ : 0 < Q) (n : ℕ) :
    trim (blocks (2^q*Q) (q+j) j)
      (step (2^q) Q (mask (2^q) (2^q*Q) ok) (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok n))) =
      tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok (n+1)) := by
  have hK : 0 < 2^q*Q := Nat.mul_pos (Nat.pow_pos (by decide)) hQ
  have pj : 0 < 2^j := Nat.pow_pos (by decide)
  rw [step_eq _ _ hQ, trim, tab, List.map_map]
  apply List.map_congr_left
  intro u hu
  rw [List.mem_range] at hu
  change mul _ _ ok _ u &&& blocks _ _ _ = _
  have e : mul (2^q) (2^q*Q) ok (low2 (2^q) (2^q*Q) (q+j) j ok n) u =
      ∑ v ∈ range (2^q*Q), 2^((q+j)*v) *
        mul (2^q) (2^q*Q) ok (fun z => (mul (2^q) (2^q*Q) ok)^[n] (unit v) z % 2^j) u := by
    have a := congrFun (iter_sum (A := 2^q) (K := 2^q*Q) (ok := ok) (range (2^q*Q))
      (fun v z => 2^((q+j)*v) * ((mul (2^q) (2^q*Q) ok)^[n] (unit v) z % 2^j)) 1) u
    refine a.trans (Finset.sum_congr rfl fun v _ => ?_)
    exact congrFun (iter_scale (A := 2^q) (K := 2^q*Q) (ok := ok) (2^((q+j)*v))
      (fun z => (mul (2^q) (2^q*Q) ok)^[n] (unit v) z % 2^j) 1) u
  have bound (v : ℕ) : mul (2^q) (2^q*Q) ok
      (fun z => (mul (2^q) (2^q*Q) ok)^[n] (unit v) z % 2^j) u < 2^(q+j) := by
    have le : mul (2^q) (2^q*Q) ok
        (fun z => (mul (2^q) (2^q*Q) ok)^[n] (unit v) z % 2^j) u ≤ 2^q * (2^j-1) := by
      unfold mul
      calc _ ≤ ∑ _a ∈ range (2^q), (2^j-1) := Finset.sum_le_sum fun a _ => by
            split
            · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ pj)
            · exact Nat.zero_le _
        _ = _ := by simp
    refine lt_of_le_of_lt le ?_
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  rw [e, blocks, tab_sum, and_blocks (Nat.le_add_left _ _) _ _ bound]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [Function.iterate_succ_apply']
  exact iter_mod (A := 2^q) (ok := ok) hK (m := 2^j)
    (f := fun z => (mul (2^q) (2^q*Q) ok)^[n] (unit v) z % 2^j)
    (g := (mul (2^q) (2^q*Q) ok)^[n] (unit v)) (fun z _ => Nat.mod_modEq _ _) 1 u hu

/-- Follow two packed matrices modulo 2^j. -/
noncomputable def walkLow (A Q L : ℕ) (m m' : List (List Bool)) (P : ℕ → List ℕ → List ℕ → Bool)
    (k : ℕ) : ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (fun n V W => P n V W) (fun _ ih n V W =>
    Bool.rec false (force (trim L (step A Q m V)) fun V => force (trim L (step A Q m' W)) fun W =>
      ih (Nat.succ n) V W) (P n V W)) k

theorem walkLow_spec {q Q j : ℕ} (hQ : 0 < Q) {ok' : ℕ → Bool}
    {P : ℕ → List ℕ → List ℕ → Bool} {k n : ℕ}
    (h : walkLow (2^q) Q (blocks (2^q*Q) (q+j) j) (mask (2^q) (2^q*Q) ok) (mask (2^q) (2^q*Q) ok') P
      k n (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok n))
      (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok' n)) = true) :
    ∀ i ≤ k, P (n+i) (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok (n+i)))
      (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok' (n+i))) = true := by
  induction k generalizing n with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            exact h
  | succ k ih =>
    change Bool.rec (motive := fun _ => Bool) false
      (force _ fun V => force _ fun W => walkLow (2^q) Q _ _ _ P k (n+1) V W) (P n _ _) = true at h
    rw [force_eq, force_eq, trim_step hQ, trim_step hQ] at h
    cases hP : P n (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok n))
        (tab (2^q*Q) (low2 (2^q) (2^q*Q) (q+j) j ok' n)) with
    | false => rw [hP] at h; exact absurd h (by simp)
    | true =>
      rw [hP] at h
      intro i hi
      cases i with
      | zero => exact hP
      | succ i =>
        have := ih h i (by omega)
        rwa [show n+1+i = n+(i+1) by ring] at this

theorem low_start {K b j : ℕ} (hj : 0 < j) : start K b = tab K (low2 A K b j ok 0) := by
  apply tab_congr
  intro u hu
  have p : 1 < 2^j := Nat.one_lt_two_pow hj.ne'
  rw [low2, Finset.sum_eq_single_of_mem u (mem_range.mpr hu)]
  · simp [unit, Nat.mod_eq_of_lt p]
  · intro v _ h
    simp [unit, h.symm]

theorem low_trace {K b j n : ℕ} (hj : j ≤ b) :
    diag b 0 (tab K (low2 A K b j ok n)) % 2^j = trace A K ok n % 2^j := by
  have e : diag b 0 (tab K (low2 A K b j ok n)) =
      ∑ v ∈ range K, (mul A K ok)^[n] (unit v) v % 2^j := by
    rw [diag_tab]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Nat.zero_add, low2, digit_sum b _ _ (mem_range.mp hv)]
    intro z
    exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).trans_le (Nat.pow_le_pow_right (by decide) hj)
  rw [e, trace, ← Finset.sum_nat_mod]

end LeanGCT.Walk
