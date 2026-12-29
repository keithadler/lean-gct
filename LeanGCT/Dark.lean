module
public import LeanGCT.Twins

/-! Why some 16-cell rings have a dark eventual state. -/
@[expose] public section
namespace LeanGCT.Twins

variable {n : ℕ}

def xorAt (a b : ZMod n) (x : Row n) : Row n :=
  fun i => x (i+a) ^^ x (i+b)

theorem xor_double (a b : ZMod n) : (xorAt a b)^[2] = xorAt (a+a) (b+b) := by
  funext x i
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, xorAt,
    add_assoc, show b+a = a+b by ring]
  cases x (i+(a+a)) <;> cases x (i+(a+b)) <;> cases x (i+(b+b)) <;> rfl

theorem xor_power (a b : ZMod n) (k : ℕ) :
    (xorAt a b)^[2^k] = xorAt (2^k*a) (2^k*b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Function.iterate_mul,ih,xor_double]
    congr 1 <;> ring

theorem dark60 (x : Row 16) : (wolfram 60)^[16] x = fun _ => false := by
  have h : wolfram (n:=16) 60 = xorAt (-1) 0 := by
    funext y i
    simp only [wolfram,xorAt,← sub_eq_add_neg, add_zero]
    cases y (i-1) <;> cases y i <;> cases y (i+1) <;> rfl
  rw [h]
  change (xorAt (-1) 0)^[2^4] x = _
  rw [xor_power]
  have e : (2:ZMod 16)^4 * (-1) = 2^4 * 0 := by decide
  funext i
  simp only [xorAt,e,Bool.xor_self]

theorem dark90 (x : Row 16) : (wolfram 90)^[8] x = fun _ => false := by
  have h : wolfram (n:=16) 90 = xorAt (-1) 1 := by
    funext y i
    simp only [wolfram,xorAt,← sub_eq_add_neg]
    cases y (i-1) <;> cases y i <;> cases y (i+1) <;> rfl
  rw [h,show 8 = (2:ℕ)^3 by decide,xor_power]
  have e : (2:ZMod 16)^3 * (-1) = 2^3 * 1 := by decide
  funext i
  simp only [xorAt,e,Bool.xor_self]

theorem dark0 (x : Row n) : wolfram 0 x = fun _ => false := by
  funext i
  simp [wolfram]

theorem and128 (x : Row n) (i : ZMod n) :
    wolfram 128 x i = (x (i-1) && x i && x (i+1)) := by
  unfold wolfram
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl

theorem lit128 : wolfram (n:=16) 128 (fun _ => true) = fun _ => true := by
  funext i
  rw [and128]
  rfl

theorem dark128 (x : Row 16) (h : x ≠ fun _ => true) :
    (wolfram 128)^[8] x = fun _ => false := by
  have z : ∃ j, x j = false := by
    by_contra hz
    apply h
    funext i
    cases q : x i with
    | false => exact False.elim (hz ⟨i,q⟩)
    | true => rfl
  obtain ⟨j,hj⟩ := z
  have spread (k : ℕ) (i : ZMod 16) (hi : (wolfram 128)^[k] x i = true) :
      ∀ d : ℕ, d ≤ k → x (i+d) = true ∧ x (i-d) = true := by
    induction k generalizing i with
    | zero => intro d hd; simp [show d = 0 by omega] at *; exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply', and128] at hi
      simp only [Bool.and_eq_true] at hi
      intro d hd
      cases d with
      | zero => exact ih i hi.1.2 0 (by omega)
      | succ d =>
        have a := (ih (i+1) hi.2 d (by omega)).1
        have b := (ih (i-1) hi.1.1 d (by omega)).2
        rw [Nat.cast_add_one,show i+(↑d+1) = i+1+d by ring,
          show i-(↑d+1) = i-1-d by ring]
        exact ⟨a,b⟩
  funext i
  cases hi : (wolfram 128)^[8] x i with
  | false => rfl
  | true =>
    have near : ∀ a : ZMod 16, a.val ≤ 8 ∨ (-a).val ≤ 8 := by decide
    rcases near (j-i) with q|q
    · have hx := (spread 8 i hi _ q).1
      simp [hj] at hx
    · have hx := (spread 8 i hi _ q).2
      rw [ZMod.natCast_zmod_val,show i - -(j-i) = j by ring, hj] at hx
      contradiction

end LeanGCT.Twins
