module
public import LeanGCT.Rank
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.ENat.Lattice

@[expose] public section
noncomputable section
namespace LeanGCT
open MvPolynomial Matrix
variable {K V W : Type*} [Field K] [Fintype V]

def project (b : W → K) (L : W → V → K) : MvPolynomial W K →ₐ[K] MvPolynomial V K :=
  MvPolynomial.aeval (fun w => C (b w) + ∑ v, C (L w v) * X v)

theorem projection_iff (d : ℕ) (f : MvPolynomial V K) :
    HasExactDet d f ↔ 0 < d ∧ ∃ b L, project b L (detPoly K d) = f := by
  have he (A : Matrix (Fin d) (Fin d) K) (B : V → Matrix (Fin d) (Fin d) K) :
      project (fun p => A p.1 p.2) (fun p v => B v p.1 p.2) (detPoly K d) =
      affineMatrixPoly d A B := by
    rw [project, detPoly, AlgHom.map_det]
    congr 1
    ext i j
    simp
  constructor
  · rintro ⟨hd,A,B,h⟩
    exact ⟨hd,_,_,(he A B).trans h⟩
  · rintro ⟨hd,b,L,h⟩
    exact ⟨hd,_,_,(he (of fun i j => b (i,j)) (fun v => of fun i j => L (i,j) v)).symm.trans h⟩

/-- Infimum over positive representation sizes. An empty family gives infinity. -/
def dc (f : MvPolynomial V K) : ℕ∞ := ⨅ d : {d // HasExactDet d f}, (d.val : ℕ∞)

theorem dc_le {d : ℕ} {f : MvPolynomial V K} (h : HasExactDet d f) : dc f ≤ d :=
  iInf_le (fun d : {d // HasExactDet d f} => (d.val : ℕ∞)) ⟨d,h⟩

theorem dc_lower (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    (↑((n * n + 1) / 2) : ℕ∞) ≤ dc (permPoly K n) := by
  apply le_iInf
  rintro ⟨d,h⟩
  have := mignon_ressayre hn h
  exact_mod_cast (show (n * n + 1) / 2 ≤ d by omega)

open scoped Classical in
/-- When a representation exists, the infimum is the least witness. -/
theorem dc_eq_find (f : MvPolynomial V K) (h : ∃ d, HasExactDet d f) :
    dc f = (Nat.find h : ℕ∞) := by
  classical
  refine le_antisymm (dc_le (Nat.find_spec h)) (le_iInf ?_)
  intro d
  exact_mod_cast Nat.find_min' h d.property

theorem dc_bound (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (↑((n * n + 1) / 2) : ℕ∞) ≤ dc (permPoly K n) := by
  by_cases hn : 2 ≤ n
  · exact dc_lower K n hn
  apply le_iInf
  rintro ⟨d,hd,_⟩
  have h : n = 0 ∨ n = 1 := by omega
  exact_mod_cast (show (n * n + 1) / 2 ≤ d by rcases h with rfl | rfl <;> omega)
end LeanGCT
