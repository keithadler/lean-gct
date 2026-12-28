module
public import LeanGCT.TwoUpdates
public import LeanGCT.LeftPermutive

@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset
abbrev Bits (n : ℕ) := Fin n → Bool

/-- At time n+1 omit the common complement bit and the two axis cells. -/
def part (n : ℕ) (right : Bool) (a : Row (n+1)) : Bits n :=
  fun i => a ⟨i.val + (if right then n+3 else 1), by split <;> omega⟩

def compact (n : ℕ) (l r : Bits n) : Pair :=
  code (centerTable (n+1) (fun j =>
    if h : -(n:ℤ) ≤ j ∧ j < 0 then l ⟨(j+n).toNat, by omega⟩
    else if h : 2 ≤ j ∧ j ≤ (n:ℤ)+1 then r ⟨(j-2).toNat, by omega⟩ else false))

theorem compact_eq (n : ℕ) (a : Row (n+1)) :
    outcome (n+1) a = compact n (part n false a) (part n true a) := by
  let b := if a 0 then toggle (n+1) (-(↑(n+1:ℕ):ℤ)) a else a
  have hb : outcome (n+1) a = outcome (n+1) b := by
    unfold b
    split
    · exact (outcome_toggle_left _ (by omega) a).symm
    · rfl
  have hz : b 0 = false := by
    unfold b
    cases ha : a 0 <;> simp [toggle, ha]
  have hs (i : Fin (2*(n+1)+1)) (hi : 0 < i.val) : b i = a i := by
    unfold b
    split
    · simp [toggle, show i.val ≠ 0 by omega]
    · rfl
  rw [hb]
  unfold outcome compact
  congr 1
  funext x y
  apply cone_eq
  intro j hj hk
  unfold rowAt
  rw [dite_eq_left (by omega)]
  by_cases he : j = -(↑(n+1:ℕ):ℤ)
  · subst j
    dsimp only
    rw [show (⟨_, _⟩ : Fin (2*(n+1)+1)) = 0 by apply Fin.ext; simp, hz]
    split_ifs <;> first | omega | rfl
  rw [hs _ (by simp only; omega)]
  simp only [part, Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; simp only; omega)

def wordMean (n : ℕ) (f : Bits n → ℝ) := (∑ w, f w) / (2:ℝ)^n

theorem part_mean (n : ℕ) (side : Bool) (f : Bits n → ℝ) :
    avg (n+1) (fun a => f (part n side a)) = wordMean n f := by
  let d := if side then n+3 else 1
  let g := fun (a : Row (n+1)) (b : Bits n) => f (fun i => part n side a i ^^ b i)
  have hl (b : Bits n) : ∑ a, g a b = ∑ a, f (part n side a) := by
    let flip := fun (a : Row (n+1)) (i : Fin (2*(n+1)+1)) =>
      if h : d ≤ i.val ∧ i.val < d+n then a i ^^ b ⟨i.val-d, by omega⟩ else a i
    have hi : Function.Involutive flip := by
      intro a
      funext i
      unfold flip
      split <;> simp
    have he (a : Row (n+1)) : g a b = f (part n side (flip a)) := by
      unfold g
      congr 1
      funext i
      change (a ⟨i.val+d, _⟩ ^^ b i) = flip a ⟨i.val+d, _⟩
      simp [flip, show i.val+d < d+n by omega]
    simp_rw [he]
    exact Equiv.sum_comp (Function.Involutive.toPerm _ hi) (fun a => f (part n side a))
  have hr (a : Row (n+1)) : ∑ b, g a b = ∑ b, f b := by
    have hi : Function.Involutive (fun b : Bits n => fun i => part n side a i ^^ b i) := by
      intro b; funext i; simp
    exact Equiv.sum_comp (Function.Involutive.toPerm _ hi) f
  have h := sum_comm (s := univ) (t := univ) (f := g)
  simp_rw [hr, hl, sum_const, card_univ, nsmul_eq_mul] at h
  rw [avg, wordMean, div_eq_div_iff (by positivity) (by positivity)]
  rw [show Fintype.card (Bits n) = 2^n by simp [Bits], Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mul_comm, ← h, mul_comm]

theorem left_mean_word (n : ℕ) (a : Row (n+1)) (f : Pair → ℝ) :
    avg (n+1) (fun b => f (outcome (n+1) (scramble (n+1) a b))) =
    wordMean n (fun w => f (compact n w (part n true a))) := by
  let toggleL := fun w : Bits n => fun i => part n false a i ^^ w i
  have hi : Function.Involutive toggleL := by
    intro b; funext i; simp [toggleL]
  have he (b : Row (n+1)) :
      outcome (n+1) (scramble (n+1) a b) =
      compact n (toggleL (part n false b)) (part n true a) := by
    rw [compact_eq]
    congr 1
    · funext i
      simp [part, scramble, toggleL, i.isLt]
    · funext i
      simp [part, scramble, show ¬ i.val + (n+3) < n+1 by omega]
  simp_rw [he]
  rw [part_mean n false (fun w => f (compact n (toggleL w) (part n true a)))]
  unfold wordMean
  exact congrArg (fun v : ℝ => v / 2^n) (Equiv.sum_comp (Function.Involutive.toPerm _ hi) (fun w => f (compact n w (part n true a))))

def rowHit (n : ℕ) (r : Bits n) (k : Pair) : ℝ :=
  wordMean n (fun l => if k = compact n l r then 1 else 0)

theorem shared_words (n : ℕ) :
    sharedCollision (n+1) = wordMean n (fun r =>
      wordMean n (fun l => rowHit n r (compact n l r))) := by
  have e (a : Row (n+1)) (k : Pair) :
      avg (n+1) (fun c => if k = outcome (n+1) (scramble (n+1) a c) then (1:ℝ) else 0)
        = rowHit n (part n true a) k :=
    left_mean_word n a (fun j => if k = j then 1 else 0)
  unfold sharedCollision
  simp_rw [e, left_mean_word]
  exact part_mean n true (fun r => wordMean n (fun l => rowHit n r (compact n l r)))

def readWord (n : ℕ) (w : ℕ) : Bits n := fun i => w.testBit i.val

theorem word_sum (n : ℕ) (f : Bits n → ℝ) :
    ∑ b, f b = ∑ w ∈ range (2^n), f (readWord n w) := by
  have h : Function.Bijective (fun w : Fin (2^n) => readWord n w.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Bits]⟩
    intro x y he
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i,hi⟩
    · have hp : 2^n ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt hp)]
  exact (h.sum_comp f).symm.trans (Fin.sum_univ_eq_sum_range (fun j => f (readWord n j)) _)

def binCount (n r : ℕ) (k : Pair) :=
  multiplicity (fun l => compact n (readWord n l) (readWord n r)) k (2^n)

def hitsAt (n r : ℕ) := ∑ k, (binCount n r k)^2

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulate f i + f i

theorem accumulate_eq (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, sum_range_succ]

def exactHits (n : ℕ) := accumulate (hitsAt n) (2^n)

theorem hit_count (n r : ℕ) (k : Pair) :
    rowHit n (readWord n r) k = (binCount n r k : ℝ) / 2^n := by
  unfold rowHit wordMean binCount
  rw [word_sum, multiplicity_eq]
  simp [eq_comm]

theorem hits_at_eq (n r : ℕ) :
    wordMean n (fun l => rowHit n (readWord n r) (compact n l (readWord n r))) =
    (hitsAt n r : ℝ) / (2^n)^2 := by
  let g := fun j => compact n (readWord n j) (readWord n r)
  have he : (∑ j ∈ range (2^n), (binCount n r (g j) : ℝ)) = (hitsAt n r : ℝ) := by
    calc
      _ = ∑ j ∈ range (2^n), ∑ k : Pair, if g j = k then (binCount n r k : ℝ) else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        unfold hitsAt
        rw [Nat.cast_sum]
        apply sum_congr rfl
        intro k _
        rw [Nat.cast_pow, sq]
        conv_rhs => lhs; unfold binCount; rw [multiplicity_eq]
        rw [← sum_filter]
        simp [g]
  unfold wordMean
  rw [word_sum]
  simp_rw [hit_count, div_eq_mul_inv]
  rw [← sum_mul, he, sq, mul_inv, mul_assoc]

theorem shared_exact (n : ℕ) :
    sharedCollision (n+1) = (exactHits n : ℝ) / (2^n)^3 := by
  rw [shared_words, wordMean, word_sum, exactHits, accumulate_eq, Nat.cast_sum]
  simp_rw [hits_at_eq, div_eq_mul_inv]
  rw [← sum_mul, pow_succ (2^n:ℝ) 2, mul_inv, mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem counts_through_five :
    exactHits 0 = 1 ∧ exactHits 1 = 6 ∧ exactHits 2 = 16 ∧
    exactHits 3 = 132 ∧ exactHits 4 = 904 := by
  decide +kernel

theorem certified_value (n k : ℕ) (h : exactHits n = k) :
    sharedCollision (n+1) = (k : ℝ) / (2^n)^3 :=
  (shared_exact n).trans (congrArg (fun x : ℕ => (x : ℝ) / (2^n)^3) h)

private theorem finite_arithmetic (f : ℕ → ℝ)
    (e0 : f 1 = (↑(1:ℕ):ℝ)/(2^0)^3) (e1 : f 2 = (↑(6:ℕ):ℝ)/(2^1)^3)
    (e2 : f 3 = (↑(16:ℕ):ℝ)/(2^2)^3) (e3 : f 4 = (↑(132:ℕ):ℝ)/(2^3)^3)
    (e4 : f 5 = (↑(904:ℕ):ℝ)/(2^4)^3) :
    ∀ t : ℕ, 1 ≤ t → t ≤ 3 → f (t+2) - 1/8 ≤ (49/64) * (f t - 1/8) := by
  intro t lo hi
  have ht : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht with rfl | rfl | rfl <;> norm_num [e0,e1,e2,e3,e4]

theorem averaged_contraction (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 3) :
    sharedCollision (t+2) - 1/8 ≤ (49/64) * (sharedCollision t - 1/8) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := counts_through_five
  exact finite_arithmetic sharedCollision (certified_value 0 1 h0) (certified_value 1 6 h1)
    (certified_value 2 16 h2) (certified_value 3 132 h3) (certified_value 4 904 h4) t lo hi

theorem averaged_three_five :
    sharedCollision 3 = 1/4 ∧ sharedCollision 5 = 113/512 := by
  obtain ⟨_,_,h2,_,h4⟩ := counts_through_five
  exact ⟨(certified_value 2 16 h2).trans (by norm_num),
    (certified_value 4 904 h4).trans (by norm_num)⟩

end LeanGCT.Circuit.PairLaw
