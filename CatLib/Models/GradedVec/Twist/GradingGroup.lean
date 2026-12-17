/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:20:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.Models.GradedVec.Twist
public import Mathlib.Algebra.Group.Units.Equiv

/-! # Recovering the grading group of a cocycle twist

The line k_g determines a unit of the skeleton monoid. Every invertible object
of Vec_G^ω is a line, and the identity k_g ⊗ k_h ≅ k_{gh} recovers multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory CategoryTheory.MonoidalCategory GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

/-- Degree g corresponds to the isomorphism class of the invertible line k_g,
giving a group isomorphism G ≃* (Skeleton Vec_G^ω)ˣ. -/
def gradingGroupEquiv : G ≃* (Skeleton (TwistedGradedVec ω hω))ˣ := by
  let : Simple (show TwistedGradedVec ω hω from line k (1 : G)) := inferInstanceAs (Simple (line k (1 : G)))
  let : Simple (𝟙_ (TwistedGradedVec ω hω)) := Simple.of_iso (lineUnitIso ω hω).symm
  let e := (simpleClassEquiv k (G := G)).trans (simpleClassEquivTensorUnits (C := TwistedGradedVec ω hω) (pointed ω hω))
  have lineClass (g : G) : (e g : Skeleton (TwistedGradedVec ω hω)) = toSkeleton (C := TwistedGradedVec ω hω) (line k g) :=
    toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso (line k g)⟩
  refine { e with map_mul' := fun g h => Units.ext ?_ }
  change (e (g*h) : Skeleton (TwistedGradedVec ω hω)) = (e g : Skeleton (TwistedGradedVec ω hω)) * (e h : Skeleton (TwistedGradedVec ω hω))
  simp only [lineClass]
  refine Eq.trans ?_ (Skeleton.toSkeleton_tensorObj (C := TwistedGradedVec ω hω) (line k g) (line k h))
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(GradedVec.lineTensorIso k g h).symm⟩

/-- A tensor equivalence Vec_G^ω ≃⊗ Vec_H^η induces a group isomorphism G ≃* H. -/
def gradingGroupOfEquivalence {H : Type u} [Group H] {η : H → H → H → kˣ}
    (hη : IsAssociatorCocycle η) (e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη)
    [e.functor.Monoidal] : G ≃* H :=
  ((gradingGroupEquiv ω hω).trans (Units.mapEquiv (Skeleton.mulEquiv e))).trans (gradingGroupEquiv η hη).symm

end CatLib.TwistedGradedVec
