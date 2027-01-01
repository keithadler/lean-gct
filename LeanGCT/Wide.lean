module
public import LeanGCT.AffineTwins
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic

/-! Rules that read k consecutive cells, and two lower bounds on the widths that are needed
to classify them. -/
@[expose] public section
namespace LeanGCT.Wide
open Twins

/-- The global map of a rule reading cells i-1, ..., i+k-2. -/
def act {k n : ℕ} (f : (Fin k → Bool) → Bool) (x : Row n) : Row n :=
  fun i => f fun j => x (i - 1 + (j.val : ZMod n))

/-- Two rules with isomorphic graphs at every width in A have isomorphic graphs at every width. -/
def Complete (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ f g : (Fin k → Bool) → Bool, (∀ n ∈ A, Conjugate (act (n:=n) f) (act g)) →
    ∀ n, 0 < n → Conjugate (act (n:=n) f) (act g)

/-- Output one only on the word 0...01. -/
def last (k : ℕ) (a : Fin k → Bool) : Bool := decide (∀ j : Fin k, a j = decide (j.val + 1 = k))

theorem last_small {k n : ℕ} (hn : 0 < n) (h : n < k) :
    act (n:=n) (last k) = act (k:=k) fun _ => false := by
  funext x i
  simp only [act, last, decide_eq_false_iff_not]
  intro t
  have a := t ⟨k-1, by omega⟩
  have b := t ⟨k-1-n, by omega⟩
  have e : ((k-1 : ℕ) : ZMod n) = ((k-1-n : ℕ) : ZMod n) := by
    conv_lhs => rw [show k-1 = k-1-n+n by omega]
    simp
  simp only [e] at a
  rw [a] at b
  simp at b
  omega

theorem last_differs {k : ℕ} (hk : 0 < k) :
    ¬Conjugate (act (n:=k) (last k)) (act (k:=k) fun _ => false) := by
  rintro ⟨e,he⟩
  have : NeZero k := ⟨hk.ne'⟩
  have same (x : Row k) : act (last k) x = act (last k) fun _ => false := by
    apply e.injective
    rw [he, he]; rfl
  have t := congrFun (same fun i => decide (i = ((k-1 : ℕ) : ZMod k))) 1
  have one : act (last k) (fun i : ZMod k => decide (i = ((k-1 : ℕ) : ZMod k))) 1 = true := by
    simp only [act, last, decide_eq_true_eq, sub_self, zero_add]
    intro j
    congr 1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt (by omega)]
    apply propext; omega
  have zero : act (last k) (fun _ : ZMod k => false) 1 = false := by
    simp only [act, last, decide_eq_false_iff_not]
    intro t
    have := t ⟨k-1, by omega⟩
    simp at this
    omega
  rw [one, zero] at t
  exact absurd t (by decide)

/-- Part (i). -/
theorem reaches {k : ℕ} (hk : 0 < k) {A : Set ℕ} (pos : ∀ n ∈ A, 0 < n) (h : Complete k A) :
    ∃ n ∈ A, k ≤ n := by
  by_contra c
  refine last_differs hk (h _ _ (fun n hn => ?_) k hk)
  rw [last_small (pos n hn) (Nat.lt_of_not_le fun l => c ⟨n,hn,l⟩)]
  exact ⟨Equiv.refl _, fun _ => rfl⟩

/-- No finite set of widths is complete for every neighbourhood. -/
theorem no_finite_set (A : Set ℕ) (fin : A.Finite) (pos : ∀ n ∈ A, 0 < n) :
    ∃ k, 3 ≤ k ∧ ¬Complete k A := by
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨b+3, by omega, fun h => ?_⟩
  obtain ⟨n,hn,l⟩ := reaches (by omega) pos h
  have := hb hn
  omega

/-- Copy cell i+a. -/
def copy (k a : ℕ) (h : a + 1 < k) (x : Fin k → Bool) : Bool := x ⟨a+1,h⟩

theorem act_copy {k n a : ℕ} (h : a + 1 < k) (x : Row n) (i : ZMod n) :
    act (copy k a h) x i = x (i + a) := by
  simp only [act, copy]
  congr 1
  push_cast
  ring

/-- If q does not divide n, some unit turns q / p into q modulo n. -/
theorem unit_between {p m n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : ¬p^(m+1) ∣ n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) * (p^m : ℕ) = (p^(m+1) : ℕ) := by
  obtain ⟨s,r,nr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have sm : s ≤ m := by
    by_contra c
    exact h ((pow_dvd_pow p (by omega)).trans (Nat.dvd_mul_right _ _))
  have co : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).mpr nr
  obtain ⟨u,u1,u2⟩ := Nat.chineseRemainder (co.pow_left s) 1 p
  have cu : Nat.Coprime u (p^s*r) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, u1.gcd_eq]; simp
    · rw [Nat.Coprime, u2.gcd_eq]; exact co
  refine ⟨ZMod.unitOfCoprime u cu, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff,
    ← Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left s)]
  constructor
  · have a : p^s ∣ u*p^m := (pow_dvd_pow p sm).trans (Nat.dvd_mul_left _ _)
    have b : p^s ∣ p^(m+1) := pow_dvd_pow p (by omega)
    exact ((Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm)
  · rw [pow_succ']; exact u2.mul_right _

theorem copies_agree {k p m n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : ¬p^(m+1) ∣ n)
    (ha : p^(m+1) + 1 < k) (hb : p^m + 1 < k) :
    Conjugate (act (n:=n) (copy k _ ha)) (act (copy k _ hb)) := by
  obtain ⟨u,hu⟩ := unit_between hp hn h
  refine ⟨Equiv.arrowCongr u⁻¹.mulLeft (Equiv.refl _), fun x => ?_⟩
  funext i
  rw [act_copy]
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, act_copy]
  congr 1
  simp only [Units.mulLeft_symm, inv_inv, Units.mulLeft_apply]
  rw [mul_add, hu]

theorem copies_differ {k p m : ℕ} (hp : p.Prime)
    (ha : p^(m+1) + 1 < k) (hb : p^m + 1 < k) :
    ¬Conjugate (act (n:=p^(m+1)) (copy k _ ha)) (act (copy k _ hb)) := by
  rintro ⟨e,he⟩
  have id1 (x : Row (p^(m+1))) : act (copy k _ ha) x = x := by
    funext i; rw [act_copy]; simp
  have id2 (x : Row (p^(m+1))) : act (copy k _ hb) x = x := by
    have := he (e.symm x)
    rw [id1, e.apply_symm_apply] at this
    exact this.symm
  have t := congrFun (id2 fun i => decide (i = 0)) 0
  rw [act_copy] at t
  simp only [zero_add, decide_true, decide_eq_true_eq] at t
  rw [ZMod.natCast_eq_zero_iff] at t
  exact absurd (Nat.le_of_dvd (Nat.pow_pos hp.pos) t)
    (Nat.not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)))

/-- Part (ii). -/
theorem multiples {k q : ℕ} (hq : IsPrimePow q) (le : q + 2 ≤ k) {A : Set ℕ}
    (pos : ∀ n ∈ A, 0 < n) (h : Complete k A) : ∃ n ∈ A, q ∣ n := by
  obtain ⟨p,m,hp,hm,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  by_contra c
  have le : p^(m+1) + 2 ≤ k := le
  have l : p^m < p^(m+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)
  refine copies_differ hp (k := k) (m := m) (by omega) (by omega)
    (h _ _ (fun n hn => ?_) _ (Nat.pow_pos hp.pos))
  exact copies_agree hp (pos n hn) (fun d => c ⟨n,hn,d⟩) _ _

end LeanGCT.Wide
