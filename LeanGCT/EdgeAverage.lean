module
public import LeanGCT.TwoUpdates

/-!
Use the eastern OR-collapse from WolframInstitute/Rule30PrizeKit,
Rule30ConeNoiseStability.coneApex_east_or, in the shared-right experiment.
The proof below works directly with integer-indexed rows.
-/
@[expose] public section
noncomputable section
namespace LeanGCT.Circuit.PairLaw
open Finset

private theorem or_step (l c x y u v : Bool) (h : (x || y) = (u || v)) :
    ((l ^^ (c || x)) || (c ^^ (x || y))) =
    ((l ^^ (c || u)) || (c ^^ (u || v))) := by
  revert l c x y u v
  decide

theorem east_or (n : ℕ) (a b : ℤ → Bool) (h : ∀ j : ℤ, j < n → a j = b j)
    (he : (a n || a (n+1)) = (b n || b (n+1))) :
    step30^[n+1] a 0 = step30^[n+1] b 0 := by
  induction n generalizing a b with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at he
    change (a (-1) ^^ (a 0 || a 1)) = (b (-1) ^^ (b 0 || b 1))
    rw [h (-1) (by omega), he]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    · intro j hj
      unfold step30
      rw [h (j-1) (by omega), h j (by omega), h (j+1) (by omega)]
    · unfold step30
      simp only [Nat.cast_succ] at he
      rw [h ((n:ℤ)-1) (by omega), h n (by omega), show (n:ℤ)+1-1 = n by omega,
        h n (by omega)]
      exact or_step _ _ _ _ _ _ he

def branch (t : ℕ) (v : Bool) :=
  edited (t+2) (fun _ _ => v)

def lastOR (t : ℕ) (a : Row (t+2)) :=
  rowAt (t+2) a ((t:ℤ)+1) || rowAt (t+2) a ((t:ℤ)+2)

theorem outcome_branch (t : ℕ) (ht : 0 < t) (a : Row (t+2)) :
    outcome (t+2) a = branch t (lastOR t a) a := by
  unfold outcome branch edited
  congr 1
  funext x y
  apply east_or (t+1)
  · intro j hj
    unfold replaceTwo
    split_ifs <;> first | rfl | omega
  · rw [show (↑(t+1:ℕ):ℤ) + 1 = (t:ℤ)+2 by omega,
        show (↑(t+1:ℕ):ℤ) = (t:ℤ)+1 by omega]
    unfold replaceTwo
    split_ifs <;> first | omega | simp [lastOR]

theorem toggle_scramble (n : ℕ) (p : ℤ) (a b : Row n) :
    scramble n (toggle n p a) b = toggle n p (scramble n a b) := by
  funext i
  unfold scramble toggle
  split_ifs <;> simp_all

theorem right_fixed (n : ℕ) (a b : Row n) (p : ℤ) (hp : 0 ≤ p) :
    rowAt n (scramble n a b) p = rowAt n a p := by
  unfold rowAt
  split
  · simp [scramble, show ¬(p+n).toNat < n by omega]
  · rfl

theorem branch_toggle (t : ℕ) (v : Bool) (a : Row (t+2)) (p : ℤ)
    (lo : (t:ℤ)+1 ≤ p) (hi : p ≤ (t:ℤ)+2) :
    branch t v (toggle (t+2) p a) = branch t v a := by
  have h : replaceTwo (t+2) (fun _ _ => v) (toggle (t+2) p a) =
      replaceTwo (t+2) (fun _ _ => v) a := by
    funext j
    unfold replaceTwo
    split
    · rw [row_toggle (by omega) (by omega), ite_eq_right (by omega)]
    · rfl
  unfold branch edited
  rw [h]

def joint (t : ℕ) (f : Row (t+2) → Pair) (a : Row (t+2)) :=
  avg (t+2) (fun b => avg (t+2) (fun c =>
    hit (t+2) f (scramble (t+2) a b) (scramble (t+2) a c)))

theorem joint_branch (t : ℕ) (ht : 0 < t) (a : Row (t+2)) :
    joint t (outcome (t+2)) a = joint t (branch t (lastOR t a)) a := by
  have e (b : Row (t+2)) : lastOR t (scramble (t+2) a b) = lastOR t a := by
    unfold lastOR
    rw [right_fixed _ _ _ _ (by omega), right_fixed _ _ _ _ (by omega)]
  unfold joint hit
  simp_rw [outcome_branch t ht, e]

theorem joint_toggle (t : ℕ) (v : Bool) (a : Row (t+2)) (p : ℤ)
    (lo : (t:ℤ)+1 ≤ p) (hi : p ≤ (t:ℤ)+2) :
    joint t (branch t v) (toggle (t+2) p a) = joint t (branch t v) a := by
  unfold joint hit
  simp_rw [toggle_scramble, branch_toggle t v _ p lo hi]

theorem joint_four (t : ℕ) (ht : 0 < t) (a : Row (t+2)) :
    let F := joint t (outcome (t+2))
    let l := toggle (t+2) ((t:ℤ)+1)
    let r := toggle (t+2) ((t:ℤ)+2)
    F a + F (l a) + F (r a) + F (l (r a)) =
      joint t (branch t false) a + 3 * joint t (branch t true) a := by
  dsimp only
  simp_rw [joint_branch t ht, joint_toggle t _ _ ((t:ℤ)+1) (by omega) (by omega),
    joint_toggle t _ _ ((t:ℤ)+2) (by omega) (by omega)]
  unfold lastOR
  simp_rw [row_toggle (t := t+2) (p := (t:ℤ)+1) (by omega) (by omega),
    row_toggle (t := t+2) (p := (t:ℤ)+2) (by omega) (by omega)]
  cases rowAt (t+2) a ((t:ℤ)+1) <;> cases rowAt (t+2) a ((t:ℤ)+2) <;>
    simp <;> ring

def activeEdge (t : ℕ) := coupled (t+2) (hit (t+2) (branch t true))

theorem edge_average (t : ℕ) (ht : 0 < t) :
    4 * sharedCollision (t+2) = fixedEdge t + 3 * activeEdge t := by
  let F := joint t (outcome (t+2))
  let l := toggle (t+2) ((t:ℤ)+1)
  let r := toggle (t+2) ((t:ℤ)+2)
  have e : (∑ a, (F a + F (l a) + F (r a) + F (l (r a)))) =
      ∑ a, (joint t (branch t false) a + 3 * joint t (branch t true) a) :=
    sum_congr rfl (fun a _ => joint_four t ht a)
  unfold l r at e
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_toggle _ ((t:ℤ)+2) (fun b => F (l b)), sum_toggle _ _ F, sum_toggle _ _ F, ← mul_sum] at e
  change 4 * avg (t+2) F = avg (t+2) (joint t (branch t false)) +
    3 * avg (t+2) (joint t (branch t true))
  unfold avg
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  linarith

end LeanGCT.Circuit.PairLaw
