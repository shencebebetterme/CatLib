/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:01:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedNormalization
public import CatLib.FusionCategory.Grading.LiftedRigidity
public import CatLib.FusionCategory.Grading.SectionChange

/-!
# Classes of extensions with specified lift

Fix a positive presentation inducing the boundary action. Its equivalence
classes of coherent associators classify actual crossed extensions equipped
with the specified lift. Arbitrary realizations admit such a presentation,
and changing it amounts to pullback of coherent associators.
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

namespace LiftedExtension
variable [CharZero k] [Finite G]

/-- A system of charged products and a coherent identification of the
action induced by its sectors with the requested categorical action. -/
structure Presentation (nd : IsMugerNondegenerate C) (D : Discrete G ⥤ BraidedAut k C)
    [D.Monoidal] where
  base : ChargedExtension k G C
  actionIso : D ≅ base.positive.action ⋙ (boundaryEquivalence k C nd).functor
  compatible : base.positive.CompatibleAction nd actionIso base.fixed.2.associator.property.1

variable {nd : IsMugerNondegenerate C}
namespace Presentation
variable (M N : Presentation nd D)

def twist : M.base.charge.Twist D :=
  M.base.positive.sectionTwist nd M.actionIso _ M.compatible

omit [Finite G] in
theorem change :
    ∃ j : M.base.fixed.2.products.ProductIso N.base.fixed.2.products,
      j.PreservesCharge M.base.charge N.base.charge ∧ j.PreservesTwist M.twist N.twist :=
  M.base.positive.exists_section_change N.base.positive nd _ _ M.actionIso N.actionIso
    M.compatible N.compatible

open CoherentReassociation

theorem liftClasses_of_realizes {E : LiftedExtension D}
    (h : M.base.RealizesLift M.twist E) :
    liftClasses M.base.positive M.twist M.base.fixed.2.associator.classOf = E.classOf := by
  let a := M.base.fixed.2.associator
  have t : M.base.RealizesLift M.twist (a.realizeLift M.base.positive M.twist) :=
    a.realizesLift M.base.positive M.twist
  exact LiftedExtension.classOf_eq_iff.mpr
    ((t.equivalent_iff h).mpr ((h.equivalent_iff h).mp (IsEquivalent.refl E)))

theorem exists_of_lift (nd : IsMugerNondegenerate C) (E : LiftedExtension D) :
    ∃ M : Presentation nd D, M.base.RealizesLift M.twist E := by
  obtain ⟨X,h⟩ := ChargedExtension.exists_extract E.extension
  obtain ⟨i,hi,q⟩ := ChargedExtension.Realizes.normalize nd (Y := E) h
  exact ⟨⟨X,i,hi⟩,q⟩

theorem surjective :
    Function.Surjective (liftClasses M.base.positive M.twist) := by
  intro x
  refine Quotient.inductionOn x fun E => ?_
  obtain ⟨N,h⟩ := exists_of_lift nd E
  obtain ⟨j,p,q⟩ := M.change N
  exact ⟨(j.pullCoherent N.base.fixed.2.associator).classOf,
    (liftClasses_pull M.base.positive N.base.positive M.twist N.twist
      N.base.fixed.2.associator j p q).trans (N.liftClasses_of_realizes h)⟩

/-- Send a coherent associator to the class of its lifted crossed realization. -/
def classification :
    CoherentReassociation.Classes M.base.fixed.2.products ≃ LiftedExtension.Classes D :=
  Equiv.ofBijective (liftClasses M.base.positive M.twist)
    ⟨M.base.positive.liftClasses_injective nd M.actionIso M.compatible,M.surjective⟩

theorem classification_mk (a : M.base.fixed.2.products.CoherentReassociation) :
    M.classification a.classOf = (a.realizeLift M.base.positive M.twist).classOf := rfl

theorem classification_pull (j : M.base.fixed.2.products.ProductIso N.base.fixed.2.products)
    (p : j.PreservesCharge M.base.charge N.base.charge) (q : j.PreservesTwist M.twist N.twist)
    (a : N.base.fixed.2.products.CoherentReassociation) :
    M.classification (j.pullCoherent a).classOf = N.classification a.classOf :=
  liftClasses_pull M.base.positive N.base.positive M.twist N.twist a j p q

end Presentation
end LiftedExtension
end CatLib
