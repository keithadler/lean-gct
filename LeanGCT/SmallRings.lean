module
public import LeanGCT.Minimal

/-! Certificates for the partitions at widths one through four. -/
@[expose] public section
namespace LeanGCT.Classification.Small
open Twins

def code1 (x : Row 1) := (x 0).toNat
def code2 (x : Row 2) := (x 0).toNat + 2 * (x 1).toNat

theorem enum1 : Enumeration 1 code1 := enumeration _ (by decide +kernel)
theorem enum2 : Enumeration 2 code2 := enumeration _ (by decide +kernel)

def iso (n a b : ℕ) := Conjugate (wolfram (n:=n) a) (wolfram b)

theorem via {n a b c : ℕ} (ha : iso n a c) (hb : iso n b c) : iso n a b := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨d,hd⟩ := hb
  refine ⟨e.trans d.symm, fun x => ?_⟩
  apply d.injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hd, he]

theorem transfer {n a b c d : ℕ} (ha : iso n a c) (hb : iso n b d) :
    iso n a b ↔ iso n c d := by
  have sym {x y : ℕ} (h : iso n x y) : iso n y x :=
    via (c:=y) ⟨Equiv.refl _,fun _ => rfl⟩ h
  exact ⟨fun h => via (sym ha) (via (sym hb) h),fun h => via ha (via hb h)⟩

variable {n : ℕ} {c : Row n → ℕ}

theorem squares {X : Type} {f g : X → X} (h : Conjugate f g) :
    Conjugate (f ∘ f) (g ∘ g) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun x => by simp only [Function.comp_apply,he]⟩

def enters (c : Row n → ℕ) (f : Row n → Row n) :=
  (rows n).countP (fun x => c (f (f x)) == c (f x))

theorem enters_eq (h : Enumeration n c) {f g : Row n → Row n} (q : Conjugate f g) :
    enters c f = enters c g := by
  obtain ⟨e,he⟩ := q
  have eq (x y : Row n) : (c (e x) == c (e y)) = (c x == c y) := by simp [h.inj.eq_iff]
  unfold enters
  rw [← (h.perm e).countP_eq (fun x => c (g (g x)) == c (g x)), List.countP_map]
  simp only [Function.comp_def, ← he, eq]

-- A packed permutation uses n bits for each image, low input first.
def rename (c : Row n → ℕ) (p : ℕ) (x : Row n) : Row n :=
  fun i => p.testBit (n * c x + i.val)

def verify (c : Row n → ℕ) (a b p q : ℕ) :=
  (a == b) || (rows n).all fun x =>
    (c (rename c q (rename c p x)) == c x) &&
    (c (rename c p (wolfram a x)) == c (wolfram b (rename c p x)))

theorem verified [NeZero n] (h : Enumeration n c) {a b p q : ℕ}
    (v : verify c a b p q = true) : iso n a b := by
  rcases Bool.or_eq_true_iff.mp v with eq|ok
  · have : a = b := eq_of_beq eq
    subst b
    exact ⟨Equiv.refl _,fun _ => rfl⟩
  have t (x : Row n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok x (h.full x))
  have inv : Function.LeftInverse (rename c q) (rename c p) :=
    fun x => h.inj (eq_of_beq (t x).1)
  exact ⟨Equiv.ofBijective _ ⟨inv.injective,Finite.injective_iff_surjective.mp inv.injective⟩,
    fun x => h.inj (eq_of_beq (t x).2)⟩

def stat1 (r : ℕ) := fixed code1 (wolfram r)
def stat2 (r : ℕ) := fixed code2 (wolfram r) + 5 * collisions code2 (wolfram r)
def stat3 (r : ℕ) :=
  let f := wolfram (n:=3) r
  collisions code3 f + 65 * (fixed code3 (f ∘ f) +
    9 * (collisions code3 (f ∘ f) + 65 * fixed code3 (cube f)))
def stat4 (r : ℕ) :=
  let f := wolfram (n:=4) r
  collisions code4 f + 257 * (enters code4 f +
    17 * (fixed code4 (f ∘ f) + 17 * fixed code4 ((f ∘ f) ∘ (f ∘ f))))

theorem inv1 {a b : ℕ} (h : iso 1 a b) : stat1 a = stat1 b := (preserves enum1 h).1
theorem inv2 {a b : ℕ} (h : iso 2 a b) : stat2 a = stat2 b := by
  unfold stat2
  rw [(preserves enum2 h).1,(preserves enum2 h).2]
theorem inv3 {a b : ℕ} (h : iso 3 a b) : stat3 a = stat3 b := by
  have t : Conjugate (cube (wolfram (n:=3) a)) (cube (wolfram b)) := by
    obtain ⟨e,he⟩ := h
    exact ⟨e,fun x => by simp only [cube,he]⟩
  dsimp only [stat3]
  rw [(preserves enum3 h).2,(preserves enum3 (squares h)).1,
      (preserves enum3 (squares h)).2,(preserves enum3 t).1]
theorem inv4 {a b : ℕ} (h : iso 4 a b) : stat4 a = stat4 b := by
  dsimp only [stat4]
  rw [(preserves enum4 h).2,enters_eq enum4 h,(preserves enum4 (squares h)).1,
      (preserves enum4 (squares (squares h))).1]

-- A proposed classifier can be arbitrary off the range of the statistics.
theorem identifies [NeZero n] (h : Enumeration n c) (stat decode : ℕ → ℕ)
    (inv : ∀ {a b}, iso n a b → stat a = stat b) (w : ℕ → ℕ × ℕ)
    (ok : (species.all fun r => verify c r (decode (stat r)) (w r).1 (w r).2) = true)
    {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    iso n a b ↔ stat a = stat b := by
  have bridge (r : ℕ) (hr : r < 256) : iso n r (rep r) :=
    symm_uniform (certificate hr).2 n (Nat.pos_of_ne_zero (NeZero.ne n))
  have link (r : ℕ) (hr : r < 256) : iso n r (decode (stat r)) := by
    have e := verified h (List.all_eq_true.mp ok _ (certificate hr).1)
    rw [← inv (bridge r hr)] at e
    exact via (bridge r hr) (via (c:=decode (stat r)) ⟨Equiv.refl _,fun _ => rfl⟩ e)
  refine ⟨inv,fun eq => ?_⟩
  have u := link a ha
  rw [eq] at u
  exact via u (link b hb)

end LeanGCT.Classification.Small
