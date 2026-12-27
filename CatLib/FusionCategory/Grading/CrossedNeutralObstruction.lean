/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:44:11 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedChargeLift
public import CatLib.FusionCategory.Grading.PicardRecoveredSectors
public import CatLib.FusionCategory.Grading.ComponentReconstruction
public import CatLib.FusionCategory.Grading.AssociatedLift

/-! # Vanishing of the fourth obstruction on a braided crossed grading

Recover the product system from the actual components and the action
from neutral translations. This compares the tensorators, so the class
in the obstruction is the chosen categorical action together with its
homomorphism on connected components.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction PicardModule
open BraidedAutEquivClass LiftClasses
open scoped Classical
attribute [local instance] FusionGrading.neutralFusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
universe u

/-- Identify the sectors from a central charge and the comparison of
its twists to a specified action, with no choice of graded realization. -/
theorem PicardMultiplication.NeutralCharge.Positive.hasSectors_of_twist
    {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive)
    {a : P.Reassociation} (ha : P.CompatibleReassociation a)
    {H : Type (u+1)} [Group H] (e : G ≃* H) (nd : IsMugerNondegenerate C)
    {ρ : H →* BraidedAutEquivClass k C} {L : Discrete H ⥤ BraidedAut k C} [L.Monoidal]
    (d : ∀ g, BraidedAut.cls (L.obj (Discrete.mk g)) = ρ g)
    (T : Discrete G ⥤ BraidedAut k C) [T.Monoidal]
    (w : ∀ (A : Discrete H ⥤ BraidedAut k C) [A.Monoidal],
      b.Twist (Discrete.monoidalFunctor e.toMonoidHom ⋙ A) →
        MonoidallyIsomorphic T (Discrete.monoidalFunctor e.toMonoidHom ⋙ A))
    (z : MonoidallyIsomorphic T (Discrete.monoidalFunctor e.toMonoidHom ⋙ L)) :
    HasSectors nd e.toMonoidHom (BraidedAut.liftClass d) P := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  let := hb.actionMonoidal nd ha
  let F := Discrete.monoidalFunctor e.symm.toMonoidHom ⋙ hb.action
  let A := F ⋙ (boundaryEquivalence k C nd).functor
  obtain ⟨M,p,h⟩ := hb.exists_normalization nd ha F e.toMonoidHom
    (MonoidallyIsomorphic.discrete_cancel e hb.action).symm
  have t : Nonempty (b.Twist (Discrete.monoidalFunctor e.toMonoidHom ⋙ A)) := by
    exact Eq.mp (congrArg (fun y : P.NeutralCharge =>
      Nonempty (y.Twist (Discrete.monoidalFunctor e.toMonoidHom ⋙ A))) h) (normalizedCharge_twist A M p (MonoidallyIsomorphic.refl _))
  exact (hasSectors_iff nd e.toMonoidHom d _).mpr ⟨F,inferInstance,
    ((MonoidallyIsomorphic.discrete_change e T A).mp (w A t.some)).symm.trans
      ((MonoidallyIsomorphic.discrete_change e T L).mp z),M,p⟩

namespace CrossedBraiding
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {D : Type (u+1)} [Category.{u} D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k D G} (B : CrossedBraiding γ) (hf : γ.IsFaithful)
    {H : Type (u+1)} [Group H] (e : G ≃* H)
local notation "C" => γ.Component 1
local notation "I" => γ.component k D 1
local notation "J" => Discrete.monoidalFunctor e.toMonoidHom
local notation "K" => Discrete.monoidalFunctor e.symm.toMonoidHom

/-- The products extracted from the grading are precisely those of
any categorical lift identified with its neutral translations. -/
theorem hasSectors :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (C)
    ∀ (nd : IsMugerNondegenerate (C)) {ρ : H →* BraidedAutEquivClass k (C)}
      {L : Discrete H ⥤ BraidedAut k (C)} [L.Monoidal]
      (d : ∀ g, BraidedAut.cls (L.obj (Discrete.mk g)) = ρ g),
      LiftComparison (I).ι ((J) ⋙ L) →
      HasSectors nd e.toMonoidHom (BraidedAut.liftClass d) (γ.picardMultiplication hf) := by
  let := B.neutralBraided
  let := BraidedFusionCategory.ofExisting k (C)
  intro nd ρ L _ d z
  let b := FusionGrading.chargeOfCentral hf B.neutral_central
  have hb : b.Positive := B.positiveCharge hf
  have ha := γ.picardReassociation_compatible hf
  exact hb.hasSectors_of_twist ha e nd d B.neutralTranslations.lift.braidedFunctor
    (fun _ _ t => B.neutralTranslations.comparison_iff.mp ⟨(B.crossingOfTwist hf t).toComparison hf⟩)
    (B.neutralTranslations.comparison_iff.mp ⟨z⟩)

include hf in
/-- Necessity with the actual categorical action and its tensorator. -/
theorem sectorObstruction₄_eq_zero :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (C)
    ∀ (nd : IsMugerNondegenerate (C)) {ρ : H →* BraidedAutEquivClass k (C)}
      {L : Discrete H ⥤ BraidedAut k (C)} [L.Monoidal]
      (d : ∀ g, BraidedAut.cls (L.obj (Discrete.mk g)) = ρ g),
      LiftComparison (I).ι ((J) ⋙ L) →
      sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClass d) = 0 := by
  let := B.neutralBraided
  let := BraidedFusionCategory.ofExisting k (C)
  intro nd ρ L _ d z
  have p := B.hasSectors hf e nd d z
  rw [sectorObstruction₄, (exists_sectors nd e.toMonoidHom (BraidedAut.liftClass d)).choose_spec.obstruction₄_congr p]
  exact γ.picard_obstruction₄_eq_zero hf

/-- The lift class obtained directly by translating the neutral component. -/
def neutralLiftClass :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (C)
    LiftClasses (B.neutralTranslations.classes.comp e.symm.toMonoidHom) := by
  letI := B.neutralBraided
  letI := BraidedFusionCategory.ofExisting k (C)
  exact BraidedAut.liftClass (F := (K) ⋙ B.neutralTranslations.lift.braidedFunctor)
    (fun x => B.neutralTranslations.lift.braidedFunctor_cls (e.symm x))

include hf in
/-- No comparison data need be supplied for the intrinsic neutral action. -/
theorem neutralLiftClass_obstruction₄_eq_zero :
    letI := B.neutralBraided
    letI := BraidedFusionCategory.ofExisting k (C)
    ∀ nd : IsMugerNondegenerate (C),
      sectorObstruction₄ nd e.toMonoidHom (B.neutralLiftClass e) = 0 := by
  let := B.neutralBraided
  let := BraidedFusionCategory.ofExisting k (C)
  intro nd
  apply B.sectorObstruction₄_eq_zero hf e nd
    (L := (K) ⋙ B.neutralTranslations.lift.braidedFunctor)
    (ρ := B.neutralTranslations.classes.comp e.symm.toMonoidHom)
    (fun x => B.neutralTranslations.lift.braidedFunctor_cls (e.symm x))
  exact (B.neutralTranslations.comparison_iff.mpr
    (MonoidallyIsomorphic.discrete_cancel e B.neutralTranslations.lift.braidedFunctor).symm).some

end CrossedBraiding
end CatLib
