module
public import LeanGCT.Complexity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
noncomputable section
namespace LeanGCT
open Matrix MvPolynomial Equiv
variable {K V : Type*} [Field K] [Fintype V]

def affine (p : MvPolynomial V K) : Prop := ∃ b : K, ∃ L : V → K,
  C b + ∑ v, C (L v) * X v = p

lemma scalar (b : K) : affine (C b : MvPolynomial V K) := ⟨b, fun _ => 0, by simp⟩
lemma coord (v : V) : affine (X v : MvPolynomial V K) := by
  classical
  exact ⟨0, fun t => if t = v then 1 else 0, by simp [apply_ite C, ite_mul]⟩

lemma realize {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι (MvPolynomial V K)) (ha : ∀ i j, affine (M i j)) :
    HasExactDet (Fintype.card ι) M.det := by
  let e := (Fintype.equivFin ι).symm
  rw [← det_submatrix_equiv_self e]
  unfold affine at ha
  choose b L he using ha
  refine ⟨Fintype.card_pos, of fun i j => b (e i) (e j),
    fun v => of fun i j => L (e i) (e j) v, ?_⟩
  unfold affineMatrixPoly
  congr 1
  apply Matrix.ext; intro i j
  exact he _ _

local notation "F" => Fin 3

theorem sign_flip {S : Type*} [CommRing S] (A : Matrix (Fin 2) (Fin 2) S) :
    A.permanent = (!![A 0 0, -A 0 1; A 1 0, A 1 1]).det := by
  rw [permanent, Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, det_fin_two, Equiv.swap_apply_def]
  ring

/-- A cycle cover chooses a column i for row zero, a distinct column j for
row two and the remaining column -i-j modulo three for row one. -/
def gadget {S : Type*} [CommRing S] (A : Matrix F F S) :
    Matrix (F ⊕ F ⊕ Fin 1) (F ⊕ F ⊕ Fin 1) S :=
  fromBlocks 1
    (of fun i => Sum.elim (fun j => if i = j then 0 else A 1 (0 - i - j)) (fun _ => 0))
    (of fun p j => Sum.elim (fun _ => 0) (fun _ => A 0 j) p)
    (fromBlocks 1 (of fun i _ => A 2 i) 0 0)


set_option maxHeartbeats 1500000 in
theorem gadget_det {S : Type*} [CommRing S] (A : Matrix F F S) :
    (gadget A).det = A.permanent := by
  let U : Matrix (Fin 1) F S := of fun _ j => A 0 j
  let B : Matrix F F S := of fun i j => if i = j then 0 else A 1 (0-i-j)
  let T : Matrix F (Fin 1) S := of fun i _ => A 2 i
  rw [gadget, det_fromBlocks_one₁₁]
  have e : (fromBlocks (1 : Matrix F F S) T (0 : Matrix (Fin 1) F S) 0 -
      (of fun (p : F ⊕ Fin 1) j => Sum.elim (fun _ => 0) (fun _ => A 0 j) p) *
      (of fun i => Sum.elim (fun j => if i = j then 0 else A 1 (0-i-j)) (fun _ : Fin 1 => 0))) =
      fromBlocks 1 T (-(U * B)) 0 := by
    ext (i|i) (j|j) <;> simp [Matrix.mul_apply,U,B]
  change (fromBlocks (1 : Matrix F F S) T (0 : Matrix (Fin 1) F S) 0 - _).det = _
  rw [e, det_fromBlocks_one₁₁, det_fin_one, permanent, Finset.univ_perm_fin_succ,
    Finset.sum_map, Fintype.sum_prod_type]
  simp only [Finset.univ_perm_fin_succ (n := 1), Finset.sum_map, Fintype.sum_prod_type,
    Fintype.sum_unique, Fin.sum_univ_succ, Fin.prod_univ_succ, Equiv.coe_toEmbedding,
    Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
    Finset.univ_eq_empty]
  simp [U,B,T,Matrix.mul_apply,Fin.sum_univ_succ,Equiv.swap_apply_def, show (-1 : F) = 2 by decide,
    show (-2 : F) = 1 by decide]
  ring

theorem dc_perm_two (K : Type*) [Field K] [CharZero K] :
    dc (permPoly K 2) = 2 := by
  apply le_antisymm
  · unfold permPoly
    rw [sign_flip]
    have negX (v : Fin 2 × Fin 2) : affine (-X v : MvPolynomial _ K) := by
      refine ⟨0, fun t => if t = v then -1 else 0, ?_⟩
      simp [apply_ite C, ite_mul]
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) K) :=
      !![X (0,0), -X (0,1); X (1,0), X (1,1)]
    have ha : ∀ i j, affine (M i j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact coord _ | exact negX _
    have h := dc_le (realize M ha)
    rw [Fintype.card_fin] at h
    exact h
  · simpa using dc_lower K 2 (by decide)

theorem dc_perm_three_le (K : Type*) [Field K] :
    dc (permPoly K 3) ≤ 7 := by
  let A : Matrix F F (MvPolynomial (F × F) K) := of fun i j => X (i,j)
  have ha : ∀ i j, affine (gadget A i j) := by
    have hz : affine (0 : MvPolynomial (F × F) K) := by simpa using (scalar (V := F × F) (0 : K))
    have hu : affine (1 : MvPolynomial (F × F) K) := by simpa using (scalar (V := F × F) (1 : K))
    rintro (i|i|i) (j|j|j) <;> simp [gadget, Matrix.one_apply, A] <;>
      (try split_ifs) <;> first | exact hz | exact hu | apply coord
  have h := dc_le (realize (gadget A) ha)
  rw [gadget_det] at h
  simpa [permPoly,A] using h
end LeanGCT
