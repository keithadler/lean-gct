module
public import LeanGCT.Rings.Small
public import LeanGCT.Rings.W21_0
public import LeanGCT.Rings.W22_0
public import LeanGCT.Rings.W22_1
public import LeanGCT.Rings.W23_0
public import LeanGCT.Rings.W23_1
public import LeanGCT.Rings.W23_2
public import LeanGCT.Rings.W23_3
public import LeanGCT.Rings.W24_0
public import LeanGCT.Rings.W24_1
public import LeanGCT.Rings.W24_2
public import LeanGCT.Rings.W24_3
public import LeanGCT.Rings.W24_4
public import LeanGCT.Rings.W24_5
public import LeanGCT.Rings.W24_6
public import LeanGCT.Rings.W24_7
public import LeanGCT.Rings.W25_0
public import LeanGCT.Rings.W25_1
public import LeanGCT.Rings.W25_2
public import LeanGCT.Rings.W25_3

/-! Wider neighbourhoods need larger rings. -/
@[expose] public section
namespace LeanGCT.Wide
open Twins Rings

/-- Rules 7739 and 14125 on four cells have isomorphic graphs at every width from 1 to 24. -/
theorem same_below_25 {n : ℕ} (pos : 0 < n) (lt : n < 25) :
    Conjugate (act (n:=n) (rule4 7739)) (act (rule4 14125)) := by
  interval_cases n
  · exact agree_of_checks (m := 1) (T := 1) (by decide) (by decide) (by decide) (w1_from0).all
  · exact agree_of_checks (m := 2) (T := 1) (by decide) (by decide) (by decide) (w2_from0).all
  · exact agree_of_checks (m := 3) (T := 1) (by decide) (by decide) (by decide) (w3_from0).all
  · exact agree_of_checks (m := 4) (T := 4) (by decide) (by decide) (by decide) (w4_from0).all
  · exact agree_of_checks (m := 5) (T := 4) (by decide) (by decide) (by decide) (w5_from0).all
  · exact agree_of_checks (m := 6) (T := 5) (by decide) (by decide) (by decide) (w6_from0).all
  · exact agree_of_checks (m := 7) (T := 6) (by decide) (by decide) (by decide) (w7_from0).all
  · exact agree_of_checks (m := 8) (T := 10) (by decide) (by decide) (by decide) (w8_from0).all
  · exact agree_of_checks (m := 9) (T := 8) (by decide) (by decide) (by decide) (w9_from0).all
  · exact agree_of_checks (m := 10) (T := 12) (by decide) (by decide) (by decide) (w10_from0).all
  · exact agree_of_checks (m := 11) (T := 22) (by decide) (by decide) (by decide) (w11_from0).all
  · exact agree_of_checks (m := 12) (T := 18) (by decide) (by decide) (by decide) (w12_from0).all
  · exact agree_of_checks (m := 13) (T := 29) (by decide) (by decide) (by decide) (w13_from0).all
  · exact agree_of_checks (m := 14) (T := 26) (by decide) (by decide) (by decide) (w14_from0).all
  · exact agree_of_checks (m := 15) (T := 25) (by decide) (by decide) (by decide) (w15_from0).all
  · exact agree_of_checks (m := 16) (T := 26) (by decide) (by decide) (by decide) (w16_from0).all
  · exact agree_of_checks (m := 16) (T := 28) (by decide) (by decide) (by decide) (w17_from0).all
  · exact agree_of_checks (m := 16) (T := 26) (by decide) (by decide) (by decide) (w18_from0).all
  · exact agree_of_checks (m := 16) (T := 32) (by decide) (by decide) (by decide) (w19_from0).all
  · exact agree_of_checks (m := 16) (T := 33) (by decide) (by decide) (by decide) (w20_from0).all
  · exact agree_of_checks (m := 16) (T := 31) (by decide) (by decide) (by decide) (w21_from0).all
  · exact agree_of_checks (m := 16) (T := 40) (by decide) (by decide) (by decide) ((w22_from0).join w22_from32).all
  · exact agree_of_checks (m := 16) (T := 41) (by decide) (by decide) (by decide) ((((w23_from0).join w23_from32).join w23_from64).join w23_from96).all
  · exact agree_of_checks (m := 16) (T := 40) (by decide) (by decide) (by decide) ((((((((w24_from0).join w24_from32).join w24_from64).join w24_from96).join w24_from128).join w24_from160).join w24_from192).join w24_from224).all

/-- Six rows that return after five steps of Rule 7739. -/
def six : List ℕ := [589269, 1178538, 2357076, 4158785, 4714152, 7576807]

theorem differ_at_25 : ¬Conjugate (act (n:=25) (rule4 7739)) (act (rule4 14125)) :=
  differ (m := 16) (by decide) returns six (by decide) ((((w25_from0).join w25_from128).join w25_from256).join w25_from384).all
    (by decide +kernel) (by decide +kernel)

/-- Part (iii). -/
theorem four_cells {A : Set ℕ} (pos : ∀ n ∈ A, 0 < n) (h : Complete 4 A) : ∃ n ∈ A, 25 ≤ n := by
  by_contra c
  exact differ_at_25 (h _ _ (fun n hn => same_below_25 (pos n hn)
    (Nat.lt_of_not_le fun l => c ⟨n,hn,l⟩)) 25 (by decide))

/-- Theorem 7. Let k be at least 3 and let A be a complete set of widths for the rules that
read k consecutive cells. Some width in A is at least k, every prime power up to k-2 divides
some width in A, and for k = 4 some width in A is at least 25. -/
theorem wider_neighbourhoods {k : ℕ} (hk : 3 ≤ k) {A : Set ℕ} (pos : ∀ n ∈ A, 0 < n)
    (h : Complete k A) :
    (∃ n ∈ A, k ≤ n) ∧
    (∀ q, IsPrimePow q → q ≤ k - 2 → ∃ n ∈ A, q ∣ n) ∧
    (k = 4 → ∃ n ∈ A, 25 ≤ n) :=
  ⟨reaches (by omega) pos h, fun _ hq le => multiples hq (by omega) pos h,
    fun e => by subst e; exact four_cells pos h⟩

end LeanGCT.Wide
