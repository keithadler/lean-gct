module
public import LeanGCT.Entries

@[expose] public section
noncomputable section
namespace LeanGCT
open Finset Matrix
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
local notation "I" => Fin n

lemma constant_zero (hn : 2 ≤ n) (o : I) (z : K)
    (h : ∑ _i ∈ univ.erase o, z = 0) : z = 0 := by
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by omega))

def block (o : I) (b c : K) (i k : I) : K :=
  if i = k then 0 else if o = i ∨ o = k then b else c

lemma hollow (hn : 2 ≤ n) (o : I) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (x : I → K) (h : ∀ i, ∑ k, block o b c i k * x k = 0) : ∀ i, x i = 0 := by
  have hs : ∑ k ∈ univ.erase o, x k = 0 := by
    apply (mul_eq_zero.mp (show b * (∑ k ∈ univ.erase o, x k) = 0 from ?_)).resolve_left hb
    rw [mul_sum, ← h o, ← sum_erase_add _ _ (mem_univ o)]
    simp only [block, ite_true, true_or, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    simp [Ne.symm (mem_erase.mp hk).1]
  have eqn (i : I) (hi : i ∈ univ.erase o) : c * x i = b * x o := by
    have hi' := Ne.symm (mem_erase.mp hi).1
    have he := h i
    rw [← sum_erase_add _ _ (mem_univ o), ← sum_erase_add _ _ hi] at he
    have he' : (∑ k ∈ (univ.erase o).erase i, block o b c i k * x k) =
        c * ∑ k ∈ (univ.erase o).erase i, x k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hki,hko⟩ := mem_erase.mp hk
      simp [block,hi',Ne.symm hki,Ne.symm (mem_erase.mp hko).1]
    rw [he'] at he
    simp only [block, hi'.symm, ite_true, ite_false, or_true, zero_mul, add_zero] at he
    rw [← sum_erase_add _ _ hi] at hs
    linear_combination c * hs - he
  have hz : b * x o = 0 := by
    apply constant_zero hn o
    rw [← sum_congr rfl eqn, ← mul_sum, hs, mul_zero]
  intro i
  by_cases hi : i = o
  · exact hi ▸ (mul_eq_zero.mp hz).resolve_left hb
  · exact (mul_eq_zero.mp ((eqn i (by simp [hi])).trans hz)).resolve_left hc


def applyBlock (o : I) (b c : K) (x : I × I → K) (i l : I) :=
  ∑ k : I, block o b c i k * x (k,l)

omit [CharZero K] in
lemma sumBlock (o : I) (b c : K) (x : I × I → K) (i : I) :
    (∑ l ∈ univ.erase o, applyBlock o b c x i l) =
    ∑ k, block o b c i k * ∑ l ∈ univ.erase o, x (k,l) := by
  simp only [applyBlock, mul_sum]
  rw [sum_comm]

/-- In the block row indexed by o the off-diagonal blocks are all the same
invertible hollow matrix. Thus the other columns of a kernel vector sum to zero.
The remaining block rows then force those columns to coincide and vanish. -/
lemma full (hn : 2 ≤ n) (o : I) (M : Matrix (I × I) (I × I) K)
    (b c : K) (hb : b ≠ 0) (hc : c ≠ 0)
    (hm : ∀ i j k l, M (i,j) (k,l) = if i = k ∨ j = l then 0 else
      if o = i ∨ o = j ∨ o = k ∨ o = l then b else c) :
    M.rank = n * n := by
  rw [Matrix.rank]
  suffices Function.Injective M.mulVecLin by
    rw [LinearMap.finrank_range_of_inj this, Module.finrank_pi]
    simp
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have eqn (i j : I) : (∑ l ∈ univ.erase j,
      applyBlock o b (if o = j ∨ o = l then b else c) x i l) = 0 := by
    have he : (∑ k : I, ∑ l : I, M (i,j) (k,l) * x (k,l)) = 0 := by
      simpa only [coe_mulVecLin, mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
        using congrFun hx (i,j)
    rw [sum_comm, ← sum_erase_add _ _ (mem_univ j)] at he
    have hz : (∑ k : I, M (i,j) (k,j) * x (k,j)) = 0 := by simp [hm]
    rw [hz, add_zero] at he
    rw [← he]
    refine sum_congr rfl fun l hl => sum_congr rfl fun k _ => ?_
    rw [hm]
    simp only [block, Ne.symm (mem_erase.mp hl).1, or_false]
    split_ifs <;> first | rfl | tauto
  have hs : ∀ k, ∑ l ∈ univ.erase o, x (k,l) = 0 := by
    apply hollow hn o hb hb
    intro i
    rw [← sumBlock]
    simpa using eqn i o
  have eq' (i j : I) (hj : j ∈ univ.erase o) :
      applyBlock o b b x i o = applyBlock o b c x i j := by
    have h := eqn i j
    rw [← sum_erase_add _ _ (show o ∈ univ.erase j by simp [Ne.symm (mem_erase.mp hj).1]),
      erase_right_comm] at h
    have ht : (∑ l ∈ univ.erase o, applyBlock o b c x i l) = 0 := by
      rw [sumBlock]; simp [hs]
    rw [← sum_erase_add _ _ hj] at ht
    have e : (∑ l ∈ (univ.erase o).erase j,
        applyBlock o b (if o = j ∨ o = l then b else c) x i l) =
        ∑ l ∈ (univ.erase o).erase j, applyBlock o b c x i l := by
      refine sum_congr rfl fun l hl => ?_
      simp [Ne.symm (mem_erase.mp hj).1, Ne.symm (mem_erase.mp (mem_erase.mp hl).2).1]
    rw [e] at h; simp only [or_true, ite_true] at h
    exact add_left_cancel (h.trans ht.symm)
  have hz (i : I) : applyBlock o b b x i o = 0 := by
    apply constant_zero hn o
    rw [sum_congr rfl (eq' i), sumBlock]
    simp [hs]
  funext ⟨k,l⟩
  by_cases hl : l = o
  · subst l
    exact hollow hn o hb hb (fun t => x (t,o)) hz k
  · exact hollow hn o hb hc (fun t => x (t,l))
      (fun i => (eq' i l (by simp [hl])).symm.trans (hz i)) k


theorem permanent_full_rank (hn : 2 ≤ n) (o : I) :
    (hessianMatrix (permPoly K n) (point K o)).rank = n * n := by
  have hb : pairMass K n ≠ 0 := by
    have hn' : (n : K) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    exact div_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (Nat.cast_ne_zero.mpr (by omega))) hn'
  apply full hn o _ _ _ hb _ (point_entry o)
  by_cases h : n = 2
  · subst n
    simpa [innerMass] using hb
  have h2 : (n : K) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  intro he
  unfold innerMass at he
  field_simp at he
  apply hb
  linear_combination -he / 2

theorem mignon_ressayre {d : ℕ} (hn : 2 ≤ n)
    (h : HasExactDet d (permPoly K n)) : n * n ≤ 2 * d := by
  let o : I := ⟨0, by omega⟩
  have hr := mignon_ressayre_hessian_lb_any_field h _ (point_zero o)
  rwa [permanent_full_rank hn] at hr
end LeanGCT
