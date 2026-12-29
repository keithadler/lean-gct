module
public import LeanGCT.Twins

/-! A criterion for adding a fixed binary mask to an XOR-linear update. -/
@[expose] public section
namespace LeanGCT.Twins

def Conjugate {X : Type} (A B : X → X) : Prop :=
  ∃ e : X ≃ X, ∀ x, e (A x) = B (e x)

variable {I : Type}

def flip (b x : I → Bool) : I → Bool := fun i => b i ^^ x i

def translate (b : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun := flip b
  invFun := flip b
  left_inv := by intro x; funext i; simp [flip]
  right_inv := by intro x; funext i; simp [flip]

/-- Even unrestricted state bijections cannot do better than a translation
when comparing an XOR-linear map with the same map plus a constant mask. -/
theorem affine_iff_fixed (A : (I → Bool) → I → Bool) (b : I → Bool)
    (add : ∀ x y, A (flip x y) = flip (A x) (A y)) :
    Conjugate A (flip b ∘ A) ↔ ∃ m, flip b (A m) = m := by
  constructor
  · rintro ⟨e,h⟩
    let z : I → Bool := fun _ => false
    have hz : A z = z := by
      have self (x : I → Bool) : flip x x = z := by funext i; simp [flip,z]
      simpa only [self] using add z z
    exact ⟨e z, by simpa [hz] using (h z).symm⟩
  · rintro ⟨m,hm⟩
    refine ⟨translate m, ?_⟩
    intro x
    change flip m (A x) = flip b (A (flip m x))
    rw [add, show flip b (flip (A m) (A x)) = flip (flip b (A m)) (A x) by
      funext i; simp [flip], hm]

variable {n : ℕ}

def parity3 (x : Row n) : Row n := fun i => x (i-1) ^^ x i ^^ x (i+1)

theorem parity_codes (x : Row n) :
    wolfram 150 x = parity3 x ∧ wolfram 105 x = flip (fun _ => true) (parity3 x) := by
  constructor <;> funext i <;> simp only [wolfram, parity3, flip] <;>
    cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl

theorem parity_add (x y : Row n) :
    parity3 (flip x y) = flip (parity3 x) (parity3 y) := by
  funext i
  simp only [parity3,flip]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;>
    cases y (i-1) <;> cases y i <;> cases y (i+1) <;> rfl

theorem fixed_mask (m : Row n) :
    flip (fun _ => true) (parity3 m) = m ↔ ∀ i, m (i+1+1) = !m i := by
  have localEq (a b c : Bool) : (true ^^ (a ^^ b ^^ c)) = b ↔ c = !a := by
    cases a <;> cases b <;> cases c <;> decide
  rw [funext_iff]
  simp only [flip, parity3, localEq]
  exact ⟨fun h i => by simpa using h (i+1),fun h i => by simpa using h (i-1)⟩

theorem mask_exists :
    (∃ m : Row n, ∀ i, m (i+1+1) = !m i) ↔ 4 ∣ n := by
  constructor
  · rintro ⟨m,h⟩
    have p (i : ZMod n) (k : ℕ) : m (i + ↑(4*k : ℕ)) = m i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 4*(k+1) = 4*k+1+1+1+1 by omega]
        simp only [Nat.cast_add_one, ← add_assoc, h, Bool.not_not, ih]
    have bad (k : ℕ) (eq : (↑(4*k+2 : ℕ) : ZMod n) = 0) : False := by
      have e := p 0 k
      rw [zero_add] at e
      rw [show 4*k+2 = 4*k+1+1 by omega, Nat.cast_add_one, Nat.cast_add_one] at eq
      have q := h (↑(4*k : ℕ))
      rw [eq,e] at q
      cases t : m 0 <;> simp [t] at q
    by_contra hn
    rcases show (∃ k, 4*k+2 = n) ∨ (∃ k, 4*k+2 = 2*n) by
      by_cases he : n % 2 = 0
      · exact Or.inl ⟨n/4, by omega⟩
      · exact Or.inr ⟨n/2, by omega⟩ with ⟨k,hk⟩ | ⟨k,hk⟩
    · apply bad k; rw [hk, ZMod.natCast_self]
    · apply bad k; rw [hk, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  · intro hn
    let r := ZMod.castHom hn (ZMod 4)
    let pat (i : ZMod 4) := decide (2 ≤ i.val)
    have q : ∀ i : ZMod 4, pat (i+1+1) = !pat i := by unfold pat; decide
    exact ⟨fun i => pat (r i),fun i => by simp only [map_add,map_one,q]⟩

/-- Rules 150 and 105 have isomorphic state graphs exactly at multiples of four. -/
theorem wolfram_150_105 :
    Conjugate (wolfram (n := n) 150) (wolfram 105) ↔ 4 ∣ n := by
  rw [show wolfram (n:=n) 150 = parity3 by funext x; exact (parity_codes x).1,
      show wolfram (n:=n) 105 = flip (fun _ => true) ∘ parity3 by
        funext x; exact (parity_codes x).2,
      affine_iff_fixed _ _ parity_add]
  simp only [fixed_mask, mask_exists]

end LeanGCT.Twins
