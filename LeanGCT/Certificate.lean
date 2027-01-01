module
public import LeanGCT.Growth
public import LeanGCT.Counts

/-! Finite certificates that two elementary rules differ at every large width of one parity. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins Finset Walk

deriving instance DecidableEq for Kind

abbrev Kind.base (c : Kind) := 2^c.rows
abbrev Kind.groups (c : Kind) := c.base^(c.len-1)

theorem Kind.groups_pos (c : Kind) : 0 < c.groups := Nat.pow_pos (Nat.pow_pos (by decide))

theorem Kind.split (c : Kind) (h : 0 < c.len) : c.size = c.base * c.groups := by
  rw [← pow_succ', Nat.sub_add_cancel h]

theorem beq_of {m n : ℕ} (h : m = n) : Nat.beq m n = true := h ▸ Nat.beq_refl m

/-- No conjugacy at widths of parity q from N on. -/
def Far (N a b q : ℕ) : Prop := ∀ n, N ≤ n → n % 2 = q → ¬Small.iso n a b

theorem Far.symm {N a b q : ℕ} (h : Far N a b q) : Far N b a q := fun n hn hq i =>
  h n hn hq (Small.via (c:=a) ⟨Equiv.refl _,fun _ => rfl⟩ i)

/-- Certified data for one count of one rule: its first values, a lower growth bound from
closed walks at a vertex, an upper growth bound from a weight, and a modulus with period C. -/
structure Rec where
  c : Kind
  r : ℕ
  T : List ℕ
  v : ℕ
  lg : ℕ
  lo : List ℕ
  w : List ℕ
  hg : ℕ
  hi : List ℕ
  m : ℕ

structure Rec.Good (x : Rec) (N C : ℕ) : Prop where
  table : ∀ n < N+C, x.c.tr x.r n = x.T.getD n 0
  low : ∀ i < C, ∀ j, x.lg^j * x.lo.getD i 0 ≤ x.c.tr x.r (N+i+C*j)
  high : ∀ i < C, ∀ j, x.c.tr x.r (N+i+C*j) ≤ x.hg^j * x.hi.getD i 0
  cycle : ∀ i j, x.c.tr x.r (N+i+C*j) ≡ x.c.tr x.r (N+i) [MOD x.m]

/-- The same residues in every entry of two packed columns. -/
def same (b K m : ℕ) (V W : List ℕ) : Bool :=
  (List.range K).all fun u => (List.range K).all fun v =>
    Nat.beq (digit b v (V.getD u 0) % m) (digit b v (W.getD u 0) % m)

def ceils (K : ℕ) (w V : List ℕ) : ℕ :=
  ((List.range K).map fun u => (V.getD u 0 + w.getD u 0 - 1) / w.getD u 0).sum

def under (K g : ℕ) (w V : List ℕ) : Bool :=
  (List.range K).all fun u => Nat.ble (V.getD u 0) (g * w.getD u 0)

def weight (K : ℕ) (w : List ℕ) : Bool :=
  Nat.beq w.length K && (List.range K).all fun u => Nat.ble 1 (w.getD u 0)

noncomputable def period (c : Kind) (ms : List (List Bool)) (b K C m : ℕ) (V : List ℕ) : Bool :=
  walk c.base c.groups ms (fun k W => !Nat.beq k C || same b K m W V) C 0 V

noncomputable def Rec.packedOK (x : Rec) (N C b K : ℕ) (ms : List (List Bool)) (n : ℕ)
    (V : List ℕ) : Bool :=
  Nat.beq (x.T.getD n 0) (diag b 0 V) &&
  (!Nat.beq n C || Nat.ble x.lg (digit b x.v (V.getD x.v 0))) &&
  (Nat.blt n N || Nat.ble (x.lo.getD (n-N) 0) (digit b x.v (V.getD x.v 0))) &&
  (!Nat.beq n N || Nat.beq x.m 1 || period x.c ms b K C x.m V)

def Rec.weightOK (x : Rec) (N C K : ℕ) (n : ℕ) (V : List ℕ) : Bool :=
  (!Nat.beq n C || under K x.hg x.w V) && (Nat.blt n N || Nat.ble (ceils K x.w V) (x.hi.getD (n-N) 0))

noncomputable def Rec.check (x : Rec) (N C : ℕ) : Bool :=
  let K := x.c.size
  let b := x.c.rows*(N+C)+1
  Nat.ble 1 x.c.len && Nat.ble 1 N && Nat.blt x.v K && weight K x.w &&
  forceBB (mask x.c.base K (x.c.test x.r)) fun ms =>
    walk x.c.base x.c.groups ms (x.packedOK N C b K ms) (N+C-1) 0 (start K b) &&
    walk x.c.base x.c.groups ms (x.weightOK N C K) (N+C-1) 0 x.w

theorem list_tab (l : List ℕ) : l = tab l.length fun i => l.getD i 0 := by
  apply List.ext_getElem (by simp)
  intro i h _
  simp [tab, h]

theorem base_lt (c : Kind) {n m : ℕ} (h : n ≤ m) : c.base^n < 2^(c.rows*m+1) := by
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ h))

theorem weight_spec {K : ℕ} {w : List ℕ} (h : weight K w = true) :
    w = tab K (fun u => w.getD u 0) ∧ ∀ u < K, 0 < w.getD u 0 := by
  rw [weight, Bool.and_eq_true_iff] at h
  constructor
  · have t := list_tab w
    rwa [Nat.eq_of_beq_eq_true h.1] at t
  · intro u hu
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h.2 u (List.mem_range.mpr hu))

theorem ceils_spec {K n : ℕ} {w : List ℕ} {f : ℕ → ℕ} (pos : ∀ u < K, 0 < w.getD u 0)
    (h : ceils K w (tab K f) ≤ n) : ∃ x : ℕ → ℕ, (∀ u < K, f u ≤ w.getD u 0 * x u) ∧
      ∑ u ∈ range K, x u ≤ n := by
  refine ⟨fun u => (f u + w.getD u 0 - 1) / w.getD u 0, ?_, ?_⟩
  · intro u hu
    have p := pos u hu
    have a := Nat.div_add_mod (f u + w.getD u 0 - 1) (w.getD u 0)
    have b := Nat.mod_lt (f u + w.getD u 0 - 1) p
    simp only
    omega
  · rw [← tab_sum]
    refine le_trans (le_of_eq ?_) h
    unfold ceils
    congr 1
    exact List.map_congr_left fun u hu => by rw [tab_get _ _ _ (List.mem_range.mp hu)]

theorem under_spec {K g : ℕ} {w : List ℕ} {f : ℕ → ℕ} (h : under K g w (tab K f) = true) :
    ∀ u < K, f u ≤ g * w.getD u 0 := by
  intro u hu
  have := Nat.le_of_ble_eq_true (List.all_eq_true.mp h u (List.mem_range.mpr hu))
  rwa [tab_get _ _ _ hu] at this

theorem same_spec {A K b m n k : ℕ} {ok : ℕ → Bool} (hn : A^n < 2^b) (hk : A^k < 2^b)
    (h : same b K m (tab K (packed A K b ok n)) (tab K (packed A K b ok k)) = true) :
    ∀ v < K, ∀ u < K, (mul A K ok)^[n] (unit v) u ≡ (mul A K ok)^[k] (unit v) u [MOD m] := by
  intro v hv u hu
  have := Nat.eq_of_beq_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv))
  rwa [tab_get _ _ _ hu, tab_get _ _ _ hu, packed_digit hn hu hv, packed_digit hk hu hv] at this

theorem period_spec {c : Kind} {ok : ℕ → Bool} {b C m n : ℕ}
    (hb : c.base^(n+C) < 2^b)
    (h : period c (mask c.base (c.base*c.groups) ok) b (c.base*c.groups) C m
      (tab (c.base*c.groups) (packed c.base (c.base*c.groups) b ok n)) = true) :
    ∀ v < c.base*c.groups, ∀ u < c.base*c.groups,
      (mul c.base (c.base*c.groups) ok)^[n+C] (unit v) u ≡
        (mul c.base (c.base*c.groups) ok)^[n] (unit v) u [MOD m] := by
  have hn : c.base^n < 2^b := lt_of_le_of_lt
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)) hb
  rw [← packed_eq] at h
  have t := walk_spec c.groups_pos h C le_rfl
  rw [Nat.zero_add, ← Function.iterate_add_apply, packed_eq, packed_eq] at t
  have q : Nat.beq C C = true := Nat.beq_refl C
  rw [q] at t
  rw [Nat.add_comm n C]
  exact same_spec (by rwa [Nat.add_comm]) hn (by simpa using t)

theorem Rec.good {x : Rec} {N C : ℕ} (h : x.check N C = true) : x.Good N C := by
  unfold Rec.check at h
  simp only [Bool.and_eq_true_iff, forceBB_eq] at h
  obtain ⟨⟨⟨⟨hl,hN⟩,hv⟩,hw⟩,hp,hh⟩ := h
  have hl : 0 < x.c.len := Nat.le_of_ble_eq_true hl
  have hN : 0 < N := Nat.le_of_ble_eq_true hN
  have e := x.c.split hl
  have tr (n : ℕ) : x.c.tr x.r n = trace x.c.base (x.c.base*x.c.groups) (x.c.test x.r) n := by
    rw [← e]
  rw [e] at hv hw hp hh
  have hv : x.v < x.c.base*x.c.groups := Nat.le_of_ble_eq_true hv
  have hK : 0 < x.c.base*x.c.groups := by omega
  have P (n : ℕ) (hn : n < N+C) := walk_spec x.c.groups_pos hp n (by omega)
  obtain ⟨wt,pos⟩ := weight_spec hw
  rw [wt] at hh
  have H (n : ℕ) (hn : n < N+C) := walk_spec x.c.groups_pos hh n (by omega)
  simp only [Nat.zero_add, packed_eq, Rec.packedOK, Bool.and_eq_true_iff] at P
  simp only [Nat.zero_add, Rec.weightOK, Bool.and_eq_true_iff] at H
  have dig (n : ℕ) (hn : n < N+C) : digit (x.c.rows*(N+C)+1) x.v ((tab (x.c.base*x.c.groups)
      (packed x.c.base (x.c.base*x.c.groups) (x.c.rows*(N+C)+1) (x.c.test x.r) n)).getD x.v 0) =
      (mul x.c.base (x.c.base*x.c.groups) (x.c.test x.r))^[n] (unit x.v) x.v := by
    rw [tab_get _ _ _ hv, packed_digit (base_lt x.c hn.le) hv hv]
  constructor
  · intro n hn
    rw [tr, ← diag_trace (base_lt x.c hn.le)]
    exact (Nat.eq_of_beq_eq_true (P n hn).1.1.1).symm
  · intro i hi j
    rw [tr]
    have a := (P C (by omega)).1.1.2
    have b := (P (N+i) (by omega)).1.2
    rw [dig C (by omega), Nat.beq_refl C] at a
    rw [dig _ (by omega), show Nat.blt (N+i) N = false by
      rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega,
      Nat.add_sub_cancel_left] at b
    exact (Nat.mul_le_mul_left _ (Nat.le_of_ble_eq_true (by simpa using b))).trans
      (Walk.low hK hv (Nat.le_of_ble_eq_true (by simpa using a)) (N+i) j)
  · intro i hi j
    rw [tr]
    have a := (H C (by omega)).1
    have b := (H (N+i) (by omega)).2
    rw [Nat.beq_refl C] at a
    rw [show Nat.blt (N+i) N = false by
      rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega,
      Nat.add_sub_cancel_left, Bool.false_or] at b
    obtain ⟨z,hz,sz⟩ := ceils_spec pos (Nat.le_of_ble_eq_true b)
    exact (Walk.high hK pos (under_spec (by simpa using a)) (N+i) j hz).trans
      (Nat.mul_le_mul_left _ sz)
  · intro i j
    rw [tr, tr]
    by_cases hC : C = 0
    · subst hC; simp; rfl
    have a := (P N (by omega)).2
    rw [Nat.beq_refl N] at a
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at a
    rcases a with a | a
    · rw [Nat.eq_of_beq_eq_true a]
      exact Nat.modEq_one
    · exact Walk.cycle hK (period_spec (base_lt x.c le_rfl) a) i j

/-! Comparing two rules. -/

def grow (N C q : ℕ) (x y : Rec) : Bool :=
  Nat.ble y.hg x.lg && Nat.ble 1 x.lg && (List.range C).all fun i =>
    !Nat.beq ((N+i) % 2) q || Nat.blt (y.hi.getD i 0) (x.lo.getD i 0)

def residue (N C q : ℕ) (x y : Rec) : Bool :=
  (List.range C).all fun i => !Nat.beq ((N+i) % 2) q ||
    !Nat.beq (x.T.getD (N+i) 0 % Nat.gcd x.m y.m) (y.T.getD (N+i) 0 % Nat.gcd x.m y.m)

theorem position {N C n : ℕ} (hC : 0 < C) (h : N ≤ n) :
    ∃ i < C, ∃ j, n = N+i+C*j :=
  ⟨(n-N) % C, Nat.mod_lt _ hC, (n-N)/C, by have := Nat.mod_add_div (n-N) C; omega⟩

theorem grow_spec {N C q : ℕ} (hC : 0 < C) (two : C % 2 = 0) {x y : Rec} (hx : x.Good N C)
    (hy : y.Good N C) (h : grow N C q x y = true) {n : ℕ} (hn : N ≤ n)
    (hq : n % 2 = q) : y.c.tr y.r n < x.c.tr x.r n := by
  simp only [grow, Bool.and_eq_true_iff] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  have a := Nat.le_of_ble_eq_true a
  have b := Nat.le_of_ble_eq_true b
  obtain ⟨i,hi,j,rfl⟩ := position hC hn
  have p : (N+i) % 2 = q := by
    rw [← hq, Nat.add_mod (N+i), Nat.mul_mod, two]; simp
  have t := List.all_eq_true.mp c i (List.mem_range.mpr hi)
  rw [p, Nat.beq_refl] at t
  have t : y.hi.getD i 0 < x.lo.getD i 0 := Nat.le_of_ble_eq_true (by simpa using t)
  calc _ ≤ _ := hy.high i hi j
    _ ≤ x.lg^j * y.hi.getD i 0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a j)
    _ < x.lg^j * x.lo.getD i 0 := Nat.mul_lt_mul_of_pos_left t (Nat.pow_pos b)
    _ ≤ _ := hx.low i hi j

theorem residue_spec {N C q : ℕ} (hC : 0 < C) (two : C % 2 = 0) {x y : Rec} (hx : x.Good N C)
    (hy : y.Good N C) (h : residue N C q x y = true) {n : ℕ} (hn : N ≤ n)
    (hq : n % 2 = q) : x.c.tr x.r n ≠ y.c.tr y.r n := by
  obtain ⟨i,hi,j,rfl⟩ := position hC hn
  have p : (N+i) % 2 = q := by
    rw [← hq, Nat.add_mod (N+i), Nat.mul_mod, two]; simp
  have t := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [p, Nat.beq_refl] at t
  intro e
  have a := (hx.cycle i j).of_dvd (Nat.gcd_dvd_left x.m y.m)
  have b := (hy.cycle i j).of_dvd (Nat.gcd_dvd_right x.m y.m)
  rw [e] at a
  have f := a.symm.trans b
  rw [hx.table _ (by omega), hy.table _ (by omega)] at f
  have : Nat.beq (x.T.getD (N+i) 0 % Nat.gcd x.m y.m) (y.T.getD (N+i) 0 % Nat.gcd x.m y.m) = true :=
    beq_of f
  rw [this] at t
  exact absurd t (by simp)

/-- Count d separates rules a and b modulo 2^j at widths N to M of parity q. -/
noncomputable def between (d : Kind) (a b q j N M : ℕ) : Bool :=
  let K := d.size
  let s := d.rows+j
  Nat.ble 1 d.len && Nat.ble 1 j && forceBB (mask d.base K (d.test a)) fun ms =>
    forceBB (mask d.base K (d.test b)) fun ms' =>
      walkLow d.base d.groups (blocks K s j) ms ms' (fun n V W => Nat.blt n N ||
        !Nat.beq (n % 2) q || !Nat.beq (diag s 0 V % 2^j) (diag s 0 W % 2^j)) M 0
        (start K s) (start K s)

theorem between_spec {d : Kind} {a b q j N M : ℕ} (h : between d a b q j N M = true) {n : ℕ}
    (lo : N ≤ n) (hi : n ≤ M) (hq : n % 2 = q) : d.tr a n ≠ d.tr b n := by
  simp only [between, Bool.and_eq_true_iff, forceBB_eq] at h
  obtain ⟨⟨hl,hj⟩,h⟩ := h
  have e := d.split (Nat.le_of_ble_eq_true hl)
  have hj : 0 < j := Nat.le_of_ble_eq_true hj
  unfold Kind.tr
  rw [e] at h ⊢
  have s1 := low_start (A := d.base) (K := d.base*d.groups) (b := d.rows+j) (ok := d.test a) hj
  have s2 := low_start (A := d.base) (K := d.base*d.groups) (b := d.rows+j) (ok := d.test b) hj
  have h' := h
  rw [show walkLow d.base d.groups (blocks (d.base*d.groups) (d.rows+j) j)
      (mask d.base (d.base*d.groups) (d.test a)) (mask d.base (d.base*d.groups) (d.test b))
      (fun n V W => Nat.blt n N || !Nat.beq (n % 2) q ||
        !Nat.beq (diag (d.rows+j) 0 V % 2^j) (diag (d.rows+j) 0 W % 2^j)) M 0
      (start (d.base*d.groups) (d.rows+j)) (start (d.base*d.groups) (d.rows+j)) =
    walkLow d.base d.groups (blocks (d.base*d.groups) (d.rows+j) j)
      (mask d.base (d.base*d.groups) (d.test a)) (mask d.base (d.base*d.groups) (d.test b))
      (fun n V W => Nat.blt n N || !Nat.beq (n % 2) q ||
        !Nat.beq (diag (d.rows+j) 0 V % 2^j) (diag (d.rows+j) 0 W % 2^j)) M 0
      (tab (d.base*d.groups) (low2 d.base (d.base*d.groups) (d.rows+j) j (d.test a) 0))
      (tab (d.base*d.groups) (low2 d.base (d.base*d.groups) (d.rows+j) j (d.test b) 0)) from
    congrArg₂ _ s1 s2] at h'
  have t := walkLow_spec d.groups_pos h' n hi
  rw [Nat.zero_add, low_trace (Nat.le_add_left _ _), low_trace (Nat.le_add_left _ _), hq,
    Nat.beq_refl, show Nat.blt n N = false by
      rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega] at t
  intro f
  rw [f, Nat.beq_refl] at t
  exact absurd t (by simp)

/-- A pair separated by residues with its own period. -/
structure Cyclic where
  a : ℕ
  b : ℕ
  q : ℕ
  c : Kind
  C : ℕ
  m : ℕ

noncomputable def Cyclic.check (x : Cyclic) (N : ℕ) : Bool :=
  let K := x.c.size
  let s := x.c.rows*(N+x.C)+1
  Nat.ble 1 x.c.len && Nat.ble 1 x.C && Nat.beq (x.C % 2) 0 &&
  forceBB (mask x.c.base K (x.c.test x.a)) fun ms =>
    forceBB (mask x.c.base K (x.c.test x.b)) fun ms' =>
      walk2 x.c.base x.c.groups ms ms' (fun n V W =>
        (!Nat.beq n N || (period x.c ms s K x.C x.m V && period x.c ms' s K x.C x.m W)) &&
        (Nat.blt n N || !Nat.beq (n % 2) x.q ||
          !Nat.beq (diag s 0 V % x.m) (diag s 0 W % x.m))) (N+x.C-1) 0 (start K s) (start K s)

theorem Cyclic.far {x : Cyclic} {N : ℕ} (hN : 0 < N) (h : x.check N = true) :
    Far N x.a x.b x.q := by
  simp only [Cyclic.check, Bool.and_eq_true_iff, forceBB_eq] at h
  obtain ⟨⟨⟨hl,hC⟩,two⟩,h⟩ := h
  intro n hn hq
  have hC : 0 < x.C := Nat.le_of_ble_eq_true hC
  have two : x.C % 2 = 0 := Nat.eq_of_beq_eq_true two
  have e := x.c.split (Nat.le_of_ble_eq_true hl)
  apply trace_separates x.c (by omega)
  unfold Kind.tr
  rw [e] at h ⊢
  have hK : 0 < x.c.base*x.c.groups := Nat.mul_pos (Nat.pow_pos (by decide)) x.c.groups_pos
  have P (k : ℕ) (hk : k < N+x.C) := walk2_spec x.c.groups_pos h k (by omega)
  simp only [Nat.zero_add, packed_eq, Bool.and_eq_true_iff] at P
  obtain ⟨i,hi,j,rfl⟩ := position hC hn
  have a := (P N (by omega)).1
  rw [Nat.beq_refl] at a
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true_iff] at a
  have b := (P (N+i) (by omega)).2
  have p : (N+i) % 2 = x.q := by
    rw [← hq, Nat.add_mod (N+i), Nat.mul_mod, two]; simp
  have hb := base_lt x.c (show N+i ≤ N+x.C by omega)
  rw [diag_trace hb, diag_trace hb, p, Nat.beq_refl, show Nat.blt (N+i) N = false by
      rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega] at b
  have u := Walk.cycle hK (period_spec (base_lt x.c le_rfl) a.1) i j
  have v := Walk.cycle hK (period_spec (base_lt x.c le_rfl) a.2) i j
  intro f
  rw [f] at u
  rw [beq_of (u.symm.trans v)] at b
  exact absurd b (by simp)

end LeanGCT.Classification
