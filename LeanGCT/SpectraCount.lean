module
public import LeanGCT.Spectra
public import LeanGCT.SmallRings

/-! The exact number of spectral families, with a test on at most five cells. -/
@[expose] public section
namespace LeanGCT.Classification.Spectra
open Twins Spectrum Function
set_option maxRecDepth 8192

/-- Merge the ten families, given by their least classical representatives. -/
def merge : ℕ → ℕ
  | 8 => 0 | 19 => 1 | 24 => 2 | 46 => 2 | 12 => 4 | 126 => 18 | 72 => 36
  | 136 => 128 | 152 => 130 | 140 => 132 | 168 => 162 | r => r

def family (r : ℕ) := merge (rep r)

theorem merged (n : ℕ) [NeZero n] : ∀ r ∈ species, Loops n r (merge r) := by
  intro r hr
  by_cases h : r ∈ [8, 19, 24, 46, 12, 126, 72, 136, 152, 140, 168]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro k
    · exact (p0_8 k).symm
    · exact (p1_19 k).symm
    · exact (p2_24 k).symm
    · exact ((p2_24 k).trans (p24_46 k)).symm
    · exact (p4_12 k).symm
    · exact (p18_126 k).symm
    · exact (p36_72 k).symm
    · exact (p128_136 k).symm
    · exact (p130_152 k).symm
    · exact (p132_140 k).symm
    · exact (p162_168 k).symm
  · have t : ∀ r ∈ species, r ∉ [8, 19, 24, 46, 12, 126, 72, 136, 152, 140, 168] →
        merge r = r := by decide +kernel
    rw [t r hr h]
    exact fun _ => rfl

theorem to_family (n : ℕ) [NeZero n] {r : ℕ} (hr : r < 256) : Loops n r (family r) := by
  have c := certificate hr
  intro k
  exact (of_conjugate (symm_uniform c.2 n (Nat.pos_of_ne_zero (NeZero.ne n))) k).trans
    (merged n _ c.1 k)

/-! Counting returns with binary words written as numbers. -/
def code5 (x : Row 5) :=
  (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat + 16 * (x 4).toNat
theorem enum5 : Enumeration 5 code5 := enumeration _ (by decide +kernel)

theorem row_code {n : ℕ} {c : Row n → ℕ} [NeZero n] (test : ∀ x, c (row n x) = x.val)
    (h : Enumeration n c) (x : Row n) : ∃ m : Fin (2^n), row n m = x ∧ c x = m.val := by
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp (h.full x)
  exact ⟨m,rfl,test m⟩

/-- One update of the word numbered m. -/
def next (n : ℕ) (c : Row n → ℕ) (r m : ℕ) : ℕ :=
  c (wolfram r (fun i => m.testBit i.val))

def tally (n : ℕ) (c : Row n → ℕ) (r k : ℕ) : ℕ :=
  (List.finRange (2^n)).countP fun m => (next n c r)^[k] m.val == m.val

theorem returns_eq {n : ℕ} [NeZero n] {c : Row n → ℕ} (test : ∀ x, c (row n x) = x.val)
    (h : Enumeration n c) (r k : ℕ) : returns (wolfram (n:=n) r) k = tally n c r k := by
  have one (x : Row n) : next n c r (c x) = c (wolfram r x) := by
    obtain ⟨m,rfl,e⟩ := row_code test h x
    rw [e]; rfl
  have all (x : Row n) (j : ℕ) : (next n c r)^[j] (c x) = c ((wolfram r)^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', ih, one]
  have full : (Finset.univ.filter fun x : Row n => (wolfram r)^[k] x = x) =
      ((rows n).filter fun x => decide ((wolfram r)^[k] x = x)).toFinset := by
    ext x; simp [h.full x]
  unfold returns tally
  rw [full, List.toFinset_card_of_nodup (h.nodup.filter _),
    ← List.countP_eq_length_filter, rows, List.countP_map]
  apply List.countP_congr
  intro m _
  simp only [comp_apply, decide_eq_true_eq, beq_iff_eq]
  rw [← h.inj.eq_iff, ← all, test]

abbrev Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
/-- Six return counts, on rings of two to five cells. -/
def probe (r : ℕ) : Six :=
  (tally 2 Small.code2 r 1, tally 3 code3 r 1, tally 3 code3 r 6,
   tally 4 code4 r 4, tally 4 code4 r 8, tally 5 code5 r 2)

theorem probe_eq {r s : ℕ} (h : ∀ n, ∀ _ : NeZero n, 2 ≤ n → n ≤ 5 → Loops n r s) :
    probe r = probe s := by
  have t2 := returns_eq (n:=2) (c:=Small.code2) (by decide +kernel) Small.enum2
  have t3 := returns_eq (n:=3) (c:=code3) (by decide +kernel) enum3
  have t4 := returns_eq (n:=4) (c:=code4) (by decide +kernel) enum4
  have t5 := returns_eq (n:=5) (c:=code5) (by decide +kernel) enum5
  unfold probe
  rw [← t2, ← t2, ← t3, ← t3, ← t3, ← t3, ← t4, ← t4, ← t4, ← t4, ← t5, ← t5,
    h 2 inferInstance (by decide) (by decide) 1, h 3 inferInstance (by decide) (by decide) 1,
    h 3 inferInstance (by decide) (by decide) 6, h 4 inferInstance (by decide) (by decide) 4,
    h 4 inferInstance (by decide) (by decide) 8, h 5 inferInstance (by decide) (by decide) 2]

def families : List ℕ := (species.map merge).dedup

theorem families_length : families.length = 77 := by decide +kernel

theorem family_mem {r : ℕ} (hr : r < 256) : family r ∈ families :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨rep r, (certificate hr).1, rfl⟩)

theorem probes_distinct : (families.map probe).Nodup := by decide +kernel

theorem probe_injective {a b : ℕ} (ha : a ∈ families) (hb : b ∈ families)
    (e : probe a = probe b) : a = b :=
  List.inj_on_of_nodup_map probes_distinct ha hb e

theorem loops_family {n : ℕ} [NeZero n] {r s : ℕ} (hr : r < 256) (hs : s < 256) :
    Loops n r s ↔ Loops n (family r) (family s) := by
  have a := to_family n hr
  have b := to_family n hs
  constructor
  · intro h k; rw [← a k, ← b k]; exact h k
  · intro h k; rw [a k, b k]; exact h k

/-- The Koopman matrix of an elementary rule on a ring of n cells. -/
noncomputable def operator (n : ℕ) [NeZero n] (r : ℕ) : Matrix (Row n) (Row n) ℂ :=
  koopman (wolfram r)

/-- Equal characteristic polynomials: the same eigenvalues with the same multiplicities. -/
def Isospectral (n : ℕ) [NeZero n] (r s : ℕ) : Prop :=
  (operator n r).charpoly = (operator n s).charpoly

theorem isospectral_iff {n : ℕ} [NeZero n] {r s : ℕ} : Isospectral n r s ↔ Loops n r s :=
  charpoly_iff _ _

/-- Widths 2 to 5 already decide equality of families. -/
theorem five_cells {r s : ℕ} (hr : r < 256) (hs : s < 256) :
    (∀ n, ∀ _ : NeZero n, 2 ≤ n → n ≤ 5 → Isospectral n r s) ↔ family r = family s := by
  constructor
  · intro h
    apply probe_injective (family_mem hr) (family_mem hs)
    apply probe_eq
    intro n hn a b
    exact (loops_family hr hs).mp (isospectral_iff.mp (h n hn a b))
  · intro h n _ _ _
    apply isospectral_iff.mpr
    apply (loops_family hr hs).mpr
    rw [h]
    exact fun _ => rfl

/-- The spectra of two elementary rules agree at every width exactly within a family. -/
theorem spectral_classification {r s : ℕ} (hr : r < 256) (hs : s < 256) :
    (∀ n, ∀ _ : NeZero n, Isospectral n r s) ↔ family r = family s := by
  refine ⟨fun h => (five_cells hr hs).mp fun n hn _ _ => h n hn, fun h n _ => ?_⟩
  apply isospectral_iff.mpr
  apply (loops_family hr hs).mpr
  rw [h]
  exact fun _ => rfl

theorem exactly_77 : ((Finset.range 256).image family).card = 77 := by
  have e : (Finset.range 256).image family = families.toFinset := by
    ext a
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact family_mem (Finset.mem_range.mp hr)
    · intro ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
      rw [← List.mem_toFinset, ← all_reps] at ht
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨r,hr,rfl⟩
  have d : families.Nodup := List.nodup_dedup _
  rw [e, List.toFinset_card_of_nodup d]
  exact families_length

end LeanGCT.Classification.Spectra
