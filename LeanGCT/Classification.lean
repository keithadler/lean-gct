module
public import LeanGCT.AffineTwins

/-! Separating elementary rules by the directed graphs at widths three and four. -/
@[expose] public section
namespace LeanGCT.Classification
open Twins

def row (n : ℕ) (x : Fin (2^n)) : Row n := fun i => x.val.testBit i.val
def rows (n : ℕ) := (List.finRange (2^n)).map (row n)
def code3 (x : Row 3) := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat
def code4 (x : Row 4) := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat

structure Enumeration (n : ℕ) (code : Row n → ℕ) : Prop where
  inj : Function.Injective code
  nodup : (rows n).Nodup
  full : ∀ x, x ∈ rows n

theorem enumeration {n : ℕ} [NeZero n] (code : Row n → ℕ)
    (test : ∀ x, code (row n x) = x.val) : Enumeration n code := by
  have inj : Function.Injective (row n) := by
    intro x y h
    exact Fin.ext (by rw [← test x, ← test y, h])
  have nd : (rows n).Nodup := List.Nodup.map inj (List.nodup_finRange _)
  have full (x : Row n) : x ∈ rows n := by
    have e : (rows n).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup nd]
      simp [rows, Row, ZMod.card]
    simpa using (show x ∈ (rows n).toFinset by rw [e]; simp)
  refine ⟨?_,nd,full⟩
  intro x y
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (full x)
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp (full y)
  rw [test,test]
  exact fun h => congrArg _ (Fin.ext h)

theorem enum3 : Enumeration 3 code3 := enumeration _ (by decide +kernel)
theorem enum4 : Enumeration 4 code4 := enumeration _ (by decide +kernel)

variable {n : ℕ} {code : Row n → ℕ}

theorem Enumeration.perm (h : Enumeration n code) (e : Row n ≃ Row n) :
    ((rows n).map e).Perm (rows n) := by
  apply (List.perm_ext_iff_of_nodup (h.nodup.map e.injective) h.nodup).mpr
  intro x
  exact iff_of_true (List.mem_map.mpr ⟨e.symm x,h.full _,e.apply_symm_apply _⟩) (h.full x)

def fixed (c : Row n → ℕ) (f : Row n → Row n) :=
  (rows n).countP (fun x => c (f x) == c x)

def collisions (c : Row n → ℕ) (f : Row n → Row n) :=
  ((rows n).map (fun x => (rows n).countP (fun y => c (f x) == c (f y)))).sum

theorem preserves (h : Enumeration n code) {f g : Row n → Row n}
    (q : Conjugate f g) :
    fixed code f = fixed code g ∧ collisions code f = collisions code g := by
  obtain ⟨e,he⟩ := q
  have p := h.perm e
  have eq (x y : Row n) : (code (e x) == code (e y)) = (code x == code y) := by
    simp [h.inj.eq_iff]
  constructor
  · unfold fixed
    rw [← p.countP_eq (fun x => code (g x) == code x), List.countP_map]
    simp only [Function.comp_def, ← he, eq]
  · unfold collisions
    rw [← (p.map (fun x => (rows n).countP (fun y => code (g x) == code (g y)))).sum_eq,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    rw [← p.countP_eq (fun y => code (g (e x)) == code (g y)), List.countP_map]
    simp only [Function.comp_def, ← he, eq]

def cube {X : Type} (f : X → X) := fun x => f (f (f x))
def key (r : ℕ) :=
  fixed code3 (cube (wolfram r)) + 9 * (collisions code3 (wolfram r) +
    65 * (fixed code4 (wolfram r) + 17 * collisions code4 (wolfram r)))

theorem invariant {a b : ℕ}
    (h3 : Conjugate (wolfram (n:=3) a) (wolfram b))
    (h4 : Conjugate (wolfram (n:=4) a) (wolfram b)) : key a = key b := by
  have t : Conjugate (cube (wolfram (n:=3) a)) (cube (wolfram b)) := by
    obtain ⟨e, he⟩ := h3
    exact ⟨e, fun x => by simp only [cube,he]⟩
  unfold key
  rw [(preserves enum3 t).1, (preserves enum3 h3).2, (preserves enum4 h4).1,
    (preserves enum4 h4).2]
-- BEGIN TABLE. Only a proposed decoder. The kernel checks every entry below.
def species : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 50, 51, 54, 56, 57, 58, 60, 62, 72, 73, 74, 76, 77, 78, 90, 94, 104, 105, 106, 108, 110, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 146, 150, 152, 154, 156, 160, 162, 164, 168, 170, 172, 178, 184, 200, 204, 232]

def decode (k : ℕ) : ℕ :=
  if k < 359321 then
    if k < 279136 then
      if k < 243491 then
        if k < 168560 then
          if k < 160370 then
            (if k < 160362 then 51 else 15)
          else
            (if k < 161748 then 170 else (if k < 161750 then 105 else 150))
        else
          if k < 238809 then
            (if k < 199630 then 204 else (if k < 204313 then 54 else 108))
          else
            (if k < 238863 then 35 else (if k < 241202 then 41 else 134))
      else
        if k < 259814 then
          if k < 258699 then
            (if k < 258648 then 140 else 45)
          else
            (if k < 259252 then 25 else (if k < 259303 then 42 else 106))
        else
          if k < 260416 then
            (if k < 259871 then 154 else (if k < 259922 then 152 else 146))
          else
            (if k < 260470 then 14 else (if k < 261093 then 30 else 73))
    else
      if k < 299651 then
        if k < 281482 then
          if k < 279193 then
            (if k < 279190 then 38 else 110)
          else
            (if k < 279702 then 62 else (if k < 279710 then 29 else 184))
        else
          if k < 299026 then
            (if k < 298422 then 44 else (if k < 298479 then 27 else 11))
          else
            (if k < 299032 then 50 else (if k < 299083 then 56 else 58))
      else
        if k < 318916 then
          if k < 300253 then
            (if k < 300196 then 138 else 28)
          else
            (if k < 301940 then 78 else (if k < 304882 then 172 else 76))
        else
          if k < 358098 then
            (if k < 318922 then 26 else (if k < 318973 then 74 else 60))
          else
            (if k < 358753 then 57 else (if k < 359319 then 10 else 13))
  else
    if k < 557866 then
      if k < 437760 then
        if k < 398533 then
          if k < 359375 then
            (if k < 359370 then 162 else 7)
          else
            (if k < 360434 then 168 else (if k < 397878 then 156 else 43))
        else
          if k < 418423 then
            (if k < 400214 then 24 else (if k < 418420 then 142 else 122))
          else
            (if k < 419593 then 34 else (if k < 421933 then 94 else 12))
      else
        if k < 458311 then
          if k < 442445 then
            (if k < 438313 then 33 else 46)
          else
            (if k < 457599 then 132 else (if k < 457650 then 37 else 9))
        else
          if k < 459532 then
            (if k < 458825 then 40 else (if k < 459478 then 130 else 6))
          else
            (if k < 460702 then 22 else (if k < 461111 then 104 else 164))
    else
      if k < 756658 then
        if k < 560720 then
          if k < 558378 then
            (if k < 558164 then 126 else 178)
          else
            (if k < 559993 then 23 else (if k < 560508 then 36 else 77))
        else
          if k < 578162 then
            (if k < 576990 then 232 else (if k < 576993 then 19 else 3))
          else
            (if k < 582845 then 136 else (if k < 637213 then 200 else 90))
      else
        if k < 995853 then
          if k < 796438 then
            (if k < 759001 then 18 else 72)
          else
            (if k < 796441 then 8 else (if k < 995852 then 2 else 160))
        else
          if k < 1253520 then
            (if k < 1055008 then 5 else (if k < 1058521 then 32 else 4))
          else
            (if k < 1254692 then 1 else (if k < 2547082 then 128 else 0))

def rep (r : ℕ) := decode (key r)

def gate (r : ℕ) (l c d : Bool) := r.testBit (4*l.toNat + 2*c.toNat + d.toNat)

def Local (r s : ℕ) (reflect invert : Bool) : Prop :=
  ∀ l c d : Bool, (invert ^^ gate r l c d) =
    gate s (invert ^^ (if reflect then d else l)) (invert ^^ c)
      (invert ^^ (if reflect then l else d))

instance (r s : ℕ) (a b : Bool) : Decidable (Local r s a b) := by
  unfold Local; infer_instance

def Symmetry (r s : ℕ) := Local r s false false ∨ Local r s false true ∨
  Local r s true false ∨ Local r s true true

instance (r s : ℕ) : Decidable (Symmetry r s) := by unfold Symmetry; infer_instance

def valid (r : ℕ) : Bool := decide (rep r ∈ species ∧ Symmetry r (rep r))

set_option maxHeartbeats 4000000 in
theorem checked : (List.range 256).all valid = true := by decide +kernel

theorem certificate {r : ℕ} (hr : r < 256) :
    rep r ∈ species ∧ Symmetry r (rep r) := by
  exact of_decide_eq_true (List.all_eq_true.mp checked r (List.mem_range.mpr hr))

def change (n : ℕ) (a b : Bool) : Row n ≃ Row n :=
  let h : Row n → Row n := fun x i => b ^^ x (if a then -i else i)
  have inv : Function.Involutive h := by
    intro x
    funext i
    cases a <;> simp [h]
  ⟨h,h,inv,inv⟩

theorem local_conjugate {r s : ℕ} {a b : Bool} (h : Local r s a b) (n : ℕ) :
    Conjugate (wolfram (n:=n) r) (wolfram s) := by
  refine ⟨change n a b, fun x => ?_⟩
  funext i
  cases a
  · exact h (x (i-1)) (x i) (x (i+1))
  · have t := h (x (-i-1)) (x (-i)) (x (-i+1))
    simpa only [wolfram, change, Equiv.coe_fn_mk, gate, ite_true,
      show -(i-1) = -i+1 by ring, show -(i+1) = -i-1 by ring] using t

def Uniform (r s : ℕ) := ∀ n : ℕ, 0 < n → Conjugate (wolfram (n:=n) r) (wolfram s)

theorem symm_uniform {r s : ℕ} (h : Symmetry r s) : Uniform r s := by
  intro n _
  rcases h with h | h | h | h <;> exact local_conjugate h n

theorem same_uniform {r s : ℕ} (hr : r < 256) (hs : s < 256) (h : rep r = rep s) :
    Uniform r s := by
  intro n hn
  obtain ⟨e,he⟩ := symm_uniform (certificate hr).2 n hn
  obtain ⟨d,hd⟩ := symm_uniform (certificate hs).2 n hn
  refine ⟨e.trans d.symm, fun x => ?_⟩
  apply d.injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hd, he, h]

/-- Two small state graphs suffice even when the bijections at each
width are unrestricted and can be chosen independently. -/
theorem two_widths {r s : ℕ} (hr : r < 256) (hs : s < 256) :
    Uniform r s ↔ Conjugate (wolfram (n:=3) r) (wolfram s) ∧
      Conjugate (wolfram (n:=4) r) (wolfram s) := by
  refine ⟨fun h => ⟨h 3 (by decide),h 4 (by decide)⟩, ?_⟩
  exact fun h => same_uniform hr hs (congrArg decode (invariant h.1 h.2))

theorem classification {r s : ℕ} (hr : r < 256) (hs : s < 256) :
    Uniform r s ↔ rep r = rep s := by
  refine ⟨fun h => ?_, same_uniform hr hs⟩
  obtain ⟨a,b⟩ := (two_widths hr hs).mp h
  exact congrArg decode (invariant a b)

set_option maxHeartbeats 3000000 in
private theorem represented :
    species.all (fun r => decide (r < 256 ∧ rep r = r)) = true := by decide +kernel

theorem all_reps : (Finset.range 256).image rep = species.toFinset := by
  ext r
  rw [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (certificate (Finset.mem_range.mp hx)).1
  · intro h
    have t : r < 256 ∧ rep r = r :=
      of_decide_eq_true (List.all_eq_true.mp represented r h)
    exact ⟨r,Finset.mem_range.mpr t.1,t.2⟩

theorem exactly_88 : ((Finset.range 256).image rep).card = 88 := by
  rw [all_reps, List.toFinset_card_of_nodup (by decide +kernel : species.Nodup)]
  rfl

end LeanGCT.Classification
