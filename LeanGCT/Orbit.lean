module
public import LeanGCT.Complexity

@[expose] public section
noncomputable section
namespace LeanGCT
open Matrix MvPolynomial Finset
variable {K I : Type*} [Field K] [DecidableEq I] [Fintype I]

/-- GL acts on the span of the variables by its columns. -/
def changeVars (g : (Matrix I I K)ˣ) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval fun j => ∑ i, C (g.val i j) * X i

lemma change_one (f : MvPolynomial I K) : changeVars 1 f = f := by
  suffices changeVars (1 : (Matrix I I K)ˣ) = AlgHom.id K _ by rw [this]; rfl
  ext i
  simp [changeVars, Matrix.one_apply, apply_ite C, ite_mul]

lemma change_mul (g h : (Matrix I I K)ˣ) (f : MvPolynomial I K) :
    changeVars (g*h) f = changeVars g (changeVars h f) := by
  suffices changeVars (g*h) = (changeVars g).comp (changeVars h) from
    DFunLike.congr_fun this f
  ext j : 1
  simp only [AlgHom.comp_apply, changeVars, aeval_X, map_sum, map_mul,
    aeval_C, algebraMap_eq, Units.val_mul, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

@[instance_reducible] def glAction : MulAction (Matrix I I K)ˣ (MvPolynomial I K) where
  smul := fun g f => changeVars g f
  one_smul := fun f => change_one f
  mul_smul := change_mul

/-- Zariski closure in coefficient coordinates. Each equation involves finitely
many coefficients. For a fixed homogeneous degree this gives ordinary affine closure. -/
def orbitClosure (f : MvPolynomial I K) : Set (MvPolynomial I K) :=
  {p | ∀ q : MvPolynomial (I →₀ ℕ) K,
    (∀ g : (Matrix I I K)ˣ, MvPolynomial.eval (fun m => (changeVars g f).coeff m) q = 0) →
    MvPolynomial.eval (fun m => p.coeff m) q = 0}

theorem orbit_subset (g : (Matrix I I K)ˣ) (f : MvPolynomial I K) :
    changeVars g f ∈ orbitClosure f := fun _ h => h g

theorem closure_of_orbit (g : (Matrix I I K)ˣ) (f : MvPolynomial I K) :
    orbitClosure (changeVars g f) = orbitClosure f := by
  ext p
  constructor
  · intro hp q h
    exact hp q fun a => by rw [← change_mul]; exact h _
  · intro hp q h
    apply hp q
    intro a
    simpa only [← change_mul, inv_mul_cancel_right] using h (a * g⁻¹)

abbrev Cells (n : ℕ) := Fin n × Fin n

/-- Embed the permanent in the leading square and pad with a fresh variable. -/
def padded (K : Type*) [Field K] {m d : ℕ} (h : m < d) :
    MvPolynomial (Cells d) K :=
  let j : Fin d := ⟨m,h⟩
  X (j,j) ^ (d-m) * rename (fun p : Cells m =>
    (Fin.castLE h.le p.1, Fin.castLE h.le p.2)) (permPoly K m)

/-- The GCT nonmembership question at a given pair of sizes. -/
def Separation (K : Type*) [Field K] {m d : ℕ} (h : m < d) : Prop :=
  padded K h ∉ orbitClosure (detPoly K d)

/-- Superpolynomial orbit-closure separation, stated as a conjecture. -/
def GCT (K : Type*) [Field K] : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ m ≥ N, ∀ d ≤ m^k, ∀ h : m < d, Separation K h
end LeanGCT
