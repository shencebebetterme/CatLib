/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.TraceUnit

/-! # Forgetting a central ribbon trace

For the center twist induced by a pivot on the original category, the
ribbon trace in the center computes the pivotal trace of the underlying
morphism. The proof compares the two choices of right dual explicitly.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Forgetting an exact pairing in the center gives an exact pairing of the
underlying objects, with the same cups and caps. -/
@[instance_reducible] def forgetCenterPairing {X Y : Center C}
    (q : ExactPairing X Y) : ExactPairing X.1 Y.1 where
  coevaluation' := q.coevaluation'.f
  evaluation' := q.evaluation'.f
  coevaluation_evaluation' := by
    simpa only [Center.comp_f, Center.whiskerLeft_f, Center.associator_inv_f,
      Center.whiskerRight_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] using
      congrArg Center.Hom.f q.coevaluation_evaluation'
  evaluation_coevaluation' := by
    simpa only [Center.comp_f, Center.whiskerLeft_f, Center.associator_hom_f,
      Center.whiskerRight_f, Center.leftUnitor_hom_f, Center.rightUnitor_inv_f] using
      congrArg Center.Hom.f q.evaluation_coevaluation'

variable [RightRigidCategory C]

/-- Closing a central strand using its half-braiding gives the same scalar
with any choice of right dual for the underlying object. -/
private theorem center_closure_of_pairing (X : Center C) (f : X.1 ⟶ X.1)
    {Y : C} (p : ExactPairing X.1 Y) :
    η_ X.1 (X.1ᘁ) ≫ f ▷ (X.1ᘁ : C) ≫ (X.2.β (X.1ᘁ)).hom ≫ ε_ X.1 (X.1ᘁ) =
      p.coevaluation' ≫ f ▷ Y ≫ (X.2.β Y).hom ≫ p.evaluation' := by
  let q : ExactPairing X.1 (X.1ᘁ : C) := inferInstance
  let e := rightDualIso p q
  have cup : p.coevaluation' ≫ X.1 ◁ e.hom = η_ X.1 (X.1ᘁ) := rightDualIso_coevaluation p q
  have cap : e.hom ▷ X.1 ≫ ε_ X.1 (X.1ᘁ) = p.evaluation' := rightDualIso_evaluation p q
  rw [← cup, Category.assoc, whisker_exchange_assoc, X.2.naturality_assoc, cap]

/-- The forgetful functor from the center sends the ribbon trace to the
pivotal trace. Compatibility means precisely that the twist composed with
the Drinfeld morphism is the original pivot. -/
theorem forget_center_ribbonTrace [RigidCategory (Center C)] (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    {X : Center C} (f : X ⟶ X) :
    (r.trace f).asHom.f = (leftQuantumTrace (f.f ≫ p.iso.hom.app X.1)).asHom := by
  let q : ExactPairing X (Xᘁ : Center C) := inferInstance
  have h := center_closure_of_pairing X (f.f ≫ (r.θ.hom.app X).f) (forgetCenterPairing q)
  rw [r.trace_eq_closure]
  simp only [Center.comp_f, Center.whiskerRight_f]
  change _ = η_ X.1 (X.1ᘁ) ≫ (f.f ≫ p.iso.hom.app X.1) ▷ (X.1ᘁ : C) ≫
    ε_ (X.1ᘁ : C) ((X.1ᘁ : C)ᘁ)
  rw [← ht X, ← Category.assoc f.f, comp_whiskerRight (f.f ≫ _) (centerDrinfeld X),
    Category.assoc, centerDrinfeld_evaluation, h]
  rfl

/-- In particular the two categorical dimensions in the restriction
multiplicity computation agree. -/
theorem forget_center_dimension [RigidCategory (Center C)] (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (X : Center C) : (r.trace (𝟙 X)).asHom.f = (p.dim X.1).asHom := by
  simpa only [Center.id_f, Category.id_comp, PivotalStructure.dim] using
    forget_center_ribbonTrace p r ht (𝟙 X)

end CatLib.FusionCenter
