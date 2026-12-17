/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:50:43 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Gauge

/-! # Changing the tensorator comparison by a modification

For a fixed degree homomorphism, a modification of the tensorator
acts on the two three-input paths. Its compatibility with the
associativity comparisons is the ordinary two-cochain gauge equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

variable {M : Model G A} {N : Model H A} {f : G →* H}

/-- An invertible modification of the canonical pseudonatural tensorator. -/
abbrev Adjustment (A : Type v) [CommGroup A] (f : G →* H) :=
  tensorator A f ≅ tensorator A f

/-- A two-cochain prescribes the components of an invertible modification. -/
def adjust (f : G →* H) (j : G → G → A) : Adjustment A f :=
  modification (fun x : Vertex G A × Vertex G A => j x.1.degree x.2.degree)
    fun a => Prod.ext (Vertex.ext a.1.eq) (Vertex.ext a.2.eq)

namespace Adjustment

variable (t : Adjustment A f)

/-- The component at the pair `(a,b)`. -/
abbrev atPair (a b : G) := t.hom.as.app (⟨a⟩,⟨b⟩)

/-- Extract the two-cochain of the tensorator modification. -/
def scalar (a b : G) : A := t.atPair a b

/-- Applying a modification to the two tensorators on the source path. -/
def source (a b c : G) :
    (viaSource A f).app ((⟨a⟩,⟨b⟩),⟨c⟩) ⟶ (viaSource A f).app ((⟨a⟩,⟨b⟩),⟨c⟩) :=
  let r := (viaSource A f).app ((⟨a⟩,⟨b⟩),⟨c⟩)
  frame r (pairCell (t.atPair a b) (𝟙 (𝟙 (⟨f c⟩ : Vertex H A)))) rfl
    (show f (a*b) * f c = f (a*(b*c)) by simp only [map_mul, mul_assoc]) ≫
  frame r (t.atPair (a*b) c)
    (show f a * f b * f c = f (a*b) * f c by rw [map_mul])
    (show f (a*b*c) = f (a*(b*c)) by rw [mul_assoc])

/-- Applying a modification to the two tensorators on the target path. -/
def target (a b c : G) :
    (viaTarget A f).app ((⟨a⟩,⟨b⟩),⟨c⟩) ⟶ (viaTarget A f).app ((⟨a⟩,⟨b⟩),⟨c⟩) :=
  let r := (viaTarget A f).app ((⟨a⟩,⟨b⟩),⟨c⟩)
  frame r (pairCell (𝟙 (𝟙 (⟨f a⟩ : Vertex H A))) (t.atPair b c))
    (show f a * f b * f c = f a * (f b * f c) by rw [mul_assoc])
    (show f a * f (b*c) = f (a*(b*c)) by rw [map_mul f a]) ≫
  frame r (t.atPair a (b*c))
    (show f a * f b * f c = f a * f (b*c) by rw [map_mul,mul_assoc]) rfl

/-- The modification gives the identity comparison on either unit edge. -/
structure Unital : Prop where
  left (a : G) : t.atPair 1 a = 𝟙 ((tensorator A f).app (⟨1⟩,⟨a⟩))
  right (a : G) : t.atPair a 1 = 𝟙 ((tensorator A f).app (⟨a⟩,⟨1⟩))

/-- The square between the two associativity modifications commutes. -/
def Compatible (F K : Gauge M N f) : Prop :=
  ∀ a b c, F.iso.atTriple a b c ≫ t.source a b c =
    t.target a b c ≫ K.iso.atTriple a b c

/-- Evaluating the square on homogeneous triples produces the usual gauge law. -/
theorem compatible_iff (F K : Gauge M N f) :
    t.Compatible F K ↔ IsAssociatorGauge F.iso.scalar K.iso.scalar t.scalar := by
  unfold Compatible IsAssociatorGauge
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  let s := t.scalar
  change (F.iso.scalar a b c * ((s a b * 1) * s (a*b) c) =
    ((1 * s b c) * s a (b*c)) * K.iso.scalar a b c) ↔ _
  rw [mul_one, one_mul, associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq',
    mul_comm (s a b), mul_comm _ (K.iso.scalar a b c)]

end Adjustment

/-- A unital modification of the tensorator compatible with the two
associativity comparisons. -/
structure Change (F K : Gauge M N f) where
  iso : Adjustment A f
  unital : iso.Unital
  square : iso.Compatible F K

/-- Every two-cochain relating normalized comparisons may itself be
normalized without changing its coboundary. -/
theorem change_iff (F K : Gauge M N f) :
    Nonempty (Change F K) ↔ AssociatorCohomologous F.iso.scalar K.iso.scalar := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.iso.scalar, (t.iso.compatible_iff _ _).mp t.square⟩
  · rintro ⟨s,hs⟩
    let t (a b : G) := s a b / s 1 1
    refine ⟨⟨adjust f t, ⟨?_,?_⟩, (Adjustment.compatible_iff _ F K).mpr ?_⟩⟩
    · intro a
      change s 1 a / s 1 1 = 1
      simpa [F.normalized.left, K.normalized.left, associatorCoboundary, eq_div_iff_mul_eq']
        using (hs 1 1 a).symm
    · intro a
      change s a 1 / s 1 1 = 1
      apply div_eq_one.mpr
      simpa [F.normalized.middle, K.normalized.middle, associatorCoboundary, eq_div_iff_mul_eq']
        using hs a 1 1
    · intro a b c
      change F.iso.scalar a b c = K.iso.scalar a b c * associatorCoboundary t a b c
      rw [hs]
      simp only [t, associatorCoboundary, div_mul_div_comm, div_div_div_cancel_right]

end CatLib.TwoCategory.Pointed.Pentagon
