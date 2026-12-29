/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:05:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedTorsor

/-!
# Realized cocycle twists of marked crossed extensions

The associator is multiplied by the given cocycle value on every triple
of pieces. This determines an actual lifted extension up to equivalence.
Any presentation and any cocycle in the class give the same result.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BimoduleFunctor CrossedBraiding
open Functor.Monoidal PicardModule FusionGrading PicardMultiplication
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {L D : Discrete G ⥤ BraidedAut k C} [L.Monoidal] [D.Monoidal]

variable [CharZero k] [Finite G]

namespace PicardMultiplication.CoherentReassociation
variable {P : PicardMultiplication k G C} {b : P.NeutralCharge}
    (hb : b.Positive) (x : b.Twist D) (a : P.CoherentReassociation)
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z)

/-- The crossed category underlying a twist is a fusion realization
of the rescaled homogeneous multiplication on the original pieces. -/
theorem twisted_target :
    ∃ R : (P.homogeneousGrading a.val).FusionRealization z,
      R.HasTarget ((a.twist hz).realizeLift hb x).extension.total := by
  let E := (a.twist hz).realizeLift hb x
  obtain ⟨r,_⟩ := (a.twist hz).realizesLift hb x
  let v := a.twist hz
  let j := v.identityCorrection
  let S := ((P.presentation v.val).rescale j.val).extensionData (v.property.1.neutralTensor j)
  let R := (S.realizationIn j.afterRescale E.extension.faithful r).ofRescale.reindex (one_mul _)
  have h (X Y Z : P.Homogeneous) :
      ((P.homogeneousGrading v.val).rescale j.val).α X Y Z =
        ((P.homogeneousGrading a.val).rescale z).α X Y Z := by
    change (1 : kˣ) • (P.comparisons (a.twist hz).val).reassociation.α X Y Z = _
    rw [one_smul,twist_val,scale_α]
  refine ⟨{ R with associativity := ?_ }, E.extension.total.action, E.extension.total.tensorAction,
    E.extension.total.crossing,rfl⟩
  intro X Y Z
  rw [← h]
  exact R.associativity X Y Z

end PicardMultiplication.CoherentReassociation

namespace LiftedExtension
variable (nd : IsMugerNondegenerate C) (E F : LiftedExtension D)
    {z w : G → G → G → kˣ} (hz : IsAssociatorCocycle z) (hw : IsAssociatorCocycle w)
local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

/-- Choose a charged presentation realizing the marked extension. -/
def presentation : Presentation nd D := (Presentation.exists_of_lift nd E).choose

theorem realizes_presentation :
    (E.presentation nd).base.RealizesLift (E.presentation nd).twist E :=
  (Presentation.exists_of_lift nd E).choose_spec

/-- A concrete cocycle twist, keeping the marking and lift on the pieces.
Unnormalized inputs are allowed because unit constraints are reconstructed. -/
def cocycleTwist : LiftedExtension D :=
  let M := E.presentation nd
  (M.base.fixed.2.associator.twist hz).realizeLift M.base.positive M.twist

theorem cocycleTwist_target :
    let M := E.presentation nd
    ∃ R : (M.base.fixed.2.products.homogeneousGrading M.base.fixed.2.associator.val).FusionRealization z,
      R.HasTarget (E.cocycleTwist nd hz).extension.total := by
  let M := E.presentation nd
  exact M.base.fixed.2.associator.twisted_target M.base.positive M.twist hz

theorem Presentation.vadd_cocycleTwist (M : Presentation nd D) :
    letI := M.torsor
    hz.cohomologyClass +ᵥ E.classOf = (E.cocycleTwist nd hz).classOf :=
  M.vadd_of_realizes (E.realizes_presentation nd) hz

/-- The geometric twist relation can be tested with any representative. -/
theorem isTwist_iff :
    IsTwist hz.cohomologyClass E F ↔ (E.cocycleTwist nd hz).IsEquivalent F := by
  let M := E.presentation nd
  let := M.torsor
  rw [← M.vadd_iff,Presentation.vadd_cocycleTwist, classOf_eq_iff]

/-- Twists of the same extension are equivalent over the lift exactly
when the cocycles differ by a coboundary. -/
theorem cocycleTwist_equivalent_iff :
    (E.cocycleTwist nd hz).IsEquivalent (E.cocycleTwist nd hw) ↔
      AssociatorCohomologous z w := by
  let M := E.presentation nd
  let := M.torsor
  rw [← classOf_eq_iff,← Presentation.vadd_cocycleTwist nd E hz M,
    ← Presentation.vadd_cocycleTwist nd E hw M, vadd_right_cancel_iff, hz.cohomologyClass_eq_iff hw]

/-- Parametrize the fiber by third cohomology after choosing the
marked crossed extension corresponding to zero. -/
def classification : H³ ≃ LiftedExtension.Classes D :=
  letI := (E.presentation nd).torsor
  Equiv.vaddConst E.classOf

theorem classification_apply (ξ : H³) :
    E.classification nd ξ = F.classOf ↔ IsTwist ξ E F :=
  (E.presentation nd).vadd_iff ξ E F

@[simp] theorem classification_zero :
    E.classification nd 0 = E.classOf := by
  let := (E.presentation nd).torsor
  exact zero_vadd H³ E.classOf

theorem classification_cocycle :
    E.classification nd hz.cohomologyClass = (E.cocycleTwist nd hz).classOf :=
  Presentation.vadd_cocycleTwist nd E hz (E.presentation nd)

include nd in
theorem existsUnique_twist :
    ∃! ξ : H³, IsTwist ξ E F := by
  refine ⟨(E.classification nd).symm F.classOf,
    (E.classification_apply nd F _).mp (Equiv.apply_symm_apply _ _),?_⟩
  intro ξ h
  exact (E.classification nd).eq_symm_apply.mpr ((E.classification_apply nd F ξ).mpr h)

/-- Test the twist relation using one normalized cocycle on the chosen
presentation instead of quantifying over presentations. -/
theorem isTwist_iff_normalized (ξ : H³) :
    IsTwist ξ E F ↔ ∃ (v : G → G → G → kˣ) (hv : IsAssociatorCocycle v),
      IsNormalizedAssociator v ∧ hv.cohomologyClass = ξ ∧ (E.cocycleTwist nd hv).IsEquivalent F := by
  constructor
  · intro h
    obtain ⟨v,hv,n,q,_⟩ := id h
    exact ⟨v,hv,n,q,(E.isTwist_iff nd F hv).mp (q.symm ▸ h)⟩
  · rintro ⟨v,hv,_,rfl,h⟩
    exact (E.isTwist_iff nd F hv).mpr h

end LiftedExtension
end CatLib
