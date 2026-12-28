module
public import LeanGCT.Timing

/-! Conway's Game of Life as clocked hardware on the infinite board.

Each cell has one register and 23 gates. The wiring matches the `life` circuit in
widget/Machine.js, which wraps the same cell round a finite board. -/

@[expose] public section
namespace LeanGCT.Circuit.Timing

/-- The wires of one cell: its register `q`, its next value `n`, and the adders between. -/
inductive Part where
  | q | x1 | s1 | m1 | k1 | c1 | x2 | s2 | m2 | k2 | c2 | s3 | c3
  | x4 | s4 | m4 | k4 | c4 | u | v | f | o | l | n
  deriving DecidableEq

abbrev LifeWire := Part × ℤ × ℤ

def lifeChip : Netlist LifeWire
  | (.q, x, y) => .reg (.n, x, y)
  | (.x1, x, y) => .comb .xor [(.q, x-1, y-1), (.q, x, y-1)]
  | (.s1, x, y) => .comb .xor [(.x1, x, y), (.q, x+1, y-1)]
  | (.m1, x, y) => .comb .and [(.q, x-1, y-1), (.q, x, y-1)]
  | (.k1, x, y) => .comb .and [(.x1, x, y), (.q, x+1, y-1)]
  | (.c1, x, y) => .comb .or [(.m1, x, y), (.k1, x, y)]
  | (.x2, x, y) => .comb .xor [(.q, x-1, y), (.q, x+1, y)]
  | (.s2, x, y) => .comb .xor [(.x2, x, y), (.q, x-1, y+1)]
  | (.m2, x, y) => .comb .and [(.q, x-1, y), (.q, x+1, y)]
  | (.k2, x, y) => .comb .and [(.x2, x, y), (.q, x-1, y+1)]
  | (.c2, x, y) => .comb .or [(.m2, x, y), (.k2, x, y)]
  | (.s3, x, y) => .comb .xor [(.q, x, y+1), (.q, x+1, y+1)]
  | (.c3, x, y) => .comb .and [(.q, x, y+1), (.q, x+1, y+1)]
  | (.x4, x, y) => .comb .xor [(.s1, x, y), (.s2, x, y)]
  | (.s4, x, y) => .comb .xor [(.x4, x, y), (.s3, x, y)]
  | (.m4, x, y) => .comb .and [(.s1, x, y), (.s2, x, y)]
  | (.k4, x, y) => .comb .and [(.x4, x, y), (.s3, x, y)]
  | (.c4, x, y) => .comb .or [(.m4, x, y), (.k4, x, y)]
  | (.u, x, y) => .comb .and [(.c1, x, y), (.c2, x, y)]
  | (.v, x, y) => .comb .and [(.c3, x, y), (.c4, x, y)]
  | (.f, x, y) => .comb .nor [(.u, x, y), (.v, x, y)]
  | (.o, x, y) => .comb .xor [(.c1, x, y), (.c2, x, y), (.c3, x, y), (.c4, x, y)]
  | (.l, x, y) => .comb .or [(.s4, x, y), (.q, x, y)]
  | (.n, x, y) => .comb .and [(.o, x, y), (.f, x, y), (.l, x, y)]

def lifeRank : Part → ℕ
  | .q => 0
  | .x1 | .m1 | .x2 | .m2 | .s3 | .c3 => 1
  | .s1 | .k1 | .s2 | .k2 => 2
  | .c1 | .c2 | .x4 | .m4 => 3
  | .s4 | .k4 | .u => 4
  | .c4 | .l => 5
  | .v | .o => 6
  | .f => 7
  | .n => 8

/-- The rule: a cell is alive next if it has three live neighbours, or two and is alive now. -/
def lifeRule (self a b c d e f g h : Bool) : Bool :=
  let k := a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat
  k == 3 || (self && k == 2)

/-- One generation on the infinite board. -/
def lifeStep (b : ℤ × ℤ → Bool) (p : ℤ × ℤ) : Bool :=
  let x := p.1
  let y := p.2
  lifeRule (b (x, y)) (b (x-1, y-1)) (b (x, y-1)) (b (x+1, y-1)) (b (x-1, y)) (b (x+1, y))
    (b (x-1, y+1)) (b (x, y+1)) (b (x+1, y+1))

theorem lifeChip_ranked : Ranked lifeChip (fun w => lifeRank w.1) := by
  rintro ⟨p, x, y⟩ op xs e
  cases p <;> simp only [lifeChip, reduceCtorEq, Driver.comb.injEq] at e
  all_goals
    obtain ⟨-, rfl⟩ := e
    simp [lifeRank]

/-- The 23 gates of a cell, as a function of nine registers. -/
def lifeGates (self a b c d e f g h : Bool) : Bool :=
  let s1 := (a ^^ b) ^^ c
  let c1 := (a && b) || ((a ^^ b) && c)
  let s2 := (d ^^ e) ^^ f
  let c2 := (d && e) || ((d ^^ e) && f)
  let s3 := g ^^ h
  let c3 := g && h
  let s4 := (s1 ^^ s2) ^^ s3
  let c4 := (s1 && s2) || ((s1 ^^ s2) && s3)
  (c1 ^^ (c2 ^^ (c3 ^^ c4))) && (!((c1 && c2) || (c3 && c4)) && (s4 || self))

/-- All 512 neighbourhoods. -/
theorem lifeGates_correct : ∀ self a b c d e f g h : Bool,
    lifeGates self a b c d e f g h = lifeRule self a b c d e f g h := by decide

theorem lifeChip_next (s : LifeWire → Bool) (h : step lifeChip s = s) (x y : ℤ) :
    s (.n, x, y) = lifeStep (fun p => s (.q, p)) (x, y) := by
  have e (p : Part) : s (p, x, y) = step lifeChip s (p, x, y) := by rw [h]
  have x1 := e .x1
  have s1 := e .s1
  have m1 := e .m1
  have k1 := e .k1
  have c1 := e .c1
  have x2 := e .x2
  have s2 := e .s2
  have m2 := e .m2
  have k2 := e .k2
  have c2 := e .c2
  have s3 := e .s3
  have c3 := e .c3
  have x4 := e .x4
  have s4 := e .s4
  have m4 := e .m4
  have k4 := e .k4
  have c4 := e .c4
  have u := e .u
  have v := e .v
  have f := e .f
  have o := e .o
  have l := e .l
  have n := e .n
  simp only [step, lifeChip, Op.eval, List.map, List.foldr, List.any, List.all, id,
    Bool.xor_false, Bool.or_false, Bool.and_true] at x1 s1 m1 k1 c1 x2 s2 m2 k2 c2 s3 c3 x4 s4 m4 k4 c4 u v f o l n
  rw [n, o, f, l, u, v, s4, c4, m4, k4, x4, c1, c2, c3, s1, s2, s3, m1, k1, m2, k2, x1, x2]
  exact lifeGates_correct _ _ _ _ _ _ _ _ _

/-- With a period of at least nine gate delays, the registers hold generation `k`
of the Game of Life after `k` clock cycles, from any starting board. -/
theorem lifeChip_correct (D : ℕ) (hD : 8 ≤ D) (inp : ℕ → LifeWire → Bool) (s : LifeWire → Bool)
    (start : step lifeChip s = s) (k : ℕ) (p : ℤ × ℤ) :
    run lifeChip D inp s k (.q, p) = (lifeStep^[k] fun p => s (.q, p)) p := by
  have bound : ∀ w : LifeWire, lifeRank w.1 ≤ D := by
    rintro ⟨w, -⟩; cases w <;> simp only [lifeRank] <;> omega
  have settled : ∀ k, step lifeChip (run lifeChip D inp s k) = run lifeChip D inp s k := by
    intro k
    cases k with
    | zero => exact start
    | succ k => exact cycle_settled _ _ lifeChip_ranked D bound _ _
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, y⟩ := p
    rw [run, cycle_source _ _ _ _ _ (by rintro ⟨op, xs, e⟩; simp [lifeChip] at e)]
    simp only [edge, lifeChip]
    rw [lifeChip_next _ (settled k), Function.iterate_succ_apply']
    congr 1
    funext q
    exact ih q

end LeanGCT.Circuit.Timing
