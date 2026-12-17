/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:07:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WindowWitness
public import CatLib.FusionCategory.Frobenius.PacketChain

/-! # Four twists on six consecutive marks detect a boundary class

Call the marks 0 through 5. The middle short diagonals are 13 and 24.
The two pentagons transfer either vanishing product of their differences
to a vanishing product involving 03 or 25. Each alternative violates
affine irreducibility on the packet at the opposite end.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

theorem WindowWitness.obstruction (w : WindowWitness B β x)
    {a b c d e f : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) (ef : Gap e f)
    (l : Thin (F a d)) (u : Thin (F b d)) (z : Thin (F c e)) (rgt : Thin (F c f)) : False := by
  have a₁ := ab.lt
  have b₁ := bc.lt
  have c₁ := cd.lt
  have d₁ := de.lt
  have e₁ := ef.lt
  have ub := (w.short bc cd).1
  have ud := (w.short bc cd).2
  have zc := (w.short cd de).1
  have ze := (w.short cd de).2
  have ld : F a d (v d) ≠ 0 := by
    rw [w.rules.symm a d]
    apply w.extend (extension_left w.ok a₁ bc cd d₁ ef)
    · rwa [w.rules.symm d b]
    · rwa [w.rules.symm d b]
    rwa [w.rules.symm d b]
  have rc : F c f (v c) ≠ 0 := w.extend (extension_right w.ok ab b₁ cd de e₁) z zc ze
  have p : CyclicFive (T a c) (T b d) (T c e) (T a d) (T b e) :=
    sorted_five w.ok a₁ b₁ c₁ d₁
  have q : CyclicFive (T b d) (T c e) (T d f) (T b e) (T c f) :=
    sorted_five w.ok b₁ c₁ d₁ e₁
  have ca := w.kills (k := a) (l := c) z ze (by grind) (by grind) (by unfold Separated; grind)
  have da := w.kills (k := a) (l := c) l ld (by grind) (by grind) (by unfold Separated; grind)
  have be := w.kills (k := b) (l := e) u ud (by grind) (by grind) (by unfold Separated; grind)
  have ce := w.kills (k := b) (l := e) z zc (by grind) (by grind) (by unfold Separated; grind)
  have bd := w.kills (k := a) (l := d) u ub (by grind) (by grind) (by unfold Separated; grind)
  have fh := w.kills (k := d) (l := f) u ub (by grind) (by grind) (by unfold Separated; grind)
  have far := w.kills (k := c) (l := f) z ze (by grind) (by grind) (by unfold Separated; grind)
  have order := CyclicFive.one_way (homogeneous β) p
    (w.support a c b (by grind) (by grind)) (w.support c e b (by grind) (by grind))
    (w.support a d b (by grind) (by grind)) ca.2 da.2 (w.rules.square _ _)
    be.1 ce.1 bd.1 u z ub
  rcases order with h|h
  · have eq := CyclicFive.transfer (homogeneous β) p.rot.rot
      (w.support c e d (by grind) (by grind)) (w.support b e d (by grind) (by grind))
      (w.support a c d (by grind) (by grind)) ce.1 ca.1 (w.rules.square _ _)
      bd.2 l u ld ud
    have t : F c e * F d a = 0 := by rw [w.rules.symm d a]; exact eq.mpr h
    have s : F c e * F d b = 0 := by rw [w.rules.symm d b]; exact h
    exact w.cannot_kill cd de ab (by grind) z t s
  have eq := CyclicFive.transfer (homogeneous β) q
    (w.support b d c (by grind) (by grind)) (w.support d f c (by grind) (by grind))
    (w.support b e c (by grind) (by grind)) fh.1 be.1 (w.rules.square _ _)
    far.1 z rgt zc rc
  exact w.cannot_kill bc cd ef (by grind) u h (eq.mp h)

def LargeWindow {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) : Prop :=
  ∀ a b c d e f : S, Gap a b → Gap b c → Gap c d → Gap d e → Gap e f →
    ¬ (Thin (τ (T a d) - 1) ∧ Thin (τ (T b d) - 1) ∧
      Thin (τ (T c e) - 1) ∧ Thin (τ (T c f) - 1))

theorem largeWindow_of_failure (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible) (hb : ∀ f : OrderedFace n S, TrivialAlong β (f.cut r).subtype)
    (bad : H1π B β ≠ 0) : LargeWindow B.ρ := by
  choose x hx using omitted B β ok size hb
  have w : WindowWitness B β x := ⟨hr,ok,size,irr,hb,bad,hx⟩
  rintro a b c d e f ab bc cd de ef ⟨l,u,z,rgt⟩
  exact w.obstruction ab bc cd de ef
    (w.rank l ab.lt.ne.symm (bc.lt.trans cd.lt).ne)
    (w.rank u bc.lt.ne.symm cd.lt.ne)
    (w.rank z cd.lt.ne.symm de.lt.ne)
    (w.rank rgt cd.lt.ne.symm (de.lt.trans ef.lt).ne)

theorem Thin.restrict {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (i : V →ₗ[ℂ] W) (inj : Function.Injective i) (eq : ∀ g x, i (ρ g x) = σ g (i x))
    {g : G} (h : Thin (σ g - 1)) : Thin (ρ g - 1) := by
  let f : LinearMap.range (ρ g - 1) →ₗ[ℂ] LinearMap.range (σ g - 1) :=
    (i.comp (LinearMap.range (ρ g - 1)).subtype).codRestrict _ (by
      rintro ⟨_,x,rfl⟩
      exact ⟨i x,show σ g (i x) - i x = i (ρ g x - x) by rw [map_sub,eq]⟩)
  have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  exact (LinearMap.finrank_le_finrank_of_injective fi).trans h

/-- On any six consecutive marks it suffices to check just four ranks,
with no upper bound on the coefficient dimension. -/
theorem joint_of_thin_window (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation)
    {a b c d e f : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) (ef : Gap e f)
    (l : Thin (B.ρ (T a d) - 1)) (u : Thin (B.ρ (T b d) - 1))
    (z : Thin (B.ρ (T c e) - 1)) (rgt : Thin (B.ρ (T c f) - 1)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq β hb
  by_contra bad
  exact largeWindow_of_failure hr ok (by omega) irr hb bad a b c d e f ab bc cd de ef
    ⟨l.restrict i inj eq,u.restrict i inj eq,z.restrict i inj eq,rgt.restrict i inj eq⟩

theorem joint_of_thin_twists (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation) (rank : ∀ i j, Thin (B.ρ (T i j) - 1)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef⟩ := six_marks size
  exact joint_of_thin_window hr ok size ss ab bc cd de ef (rank _ _) (rank _ _) (rank _ _) (rank _ _)

end CatLib.Frobenius.External.Chord
