/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:21:39 +08:00
-/
import CatLib.FusionCategory.Grading.IntrinsicDimension

open CategoryTheory CatLib CatLib.FusionCenter
open scoped Classical
attribute [local instance] FusionGrading.neutralFusionCategory centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false

variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)

example (h : γ.IsFaithful) (p : PivotalStructure C)
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (t : ∀ i : SimpleClass (Center (γ.Component 1)), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k)^2 * categoricalDimOfIso k t :=
  γ.centerCategoricalDim_of_pivotal h p s t

#print axioms BasedRingData.componentCharacterWeight_translate
#print axioms BasedRingData.characterWeight_eq_card_mul_neutral
#print axioms FusionGrading.categoricalDim_of_pivotal
#print axioms FusionGrading.neutralPivotal
#print axioms FusionGrading.centerCategoricalDim_of_pivotal
#print axioms FusionGrading.componentNorm_pullback
#print axioms FusionGrading.categoricalDim_of_pivotalCover
#print axioms FusionGrading.categoricalDim_complex
#print axioms FusionGrading.centerCategoricalDim_of_squares
#print axioms FusionGrading.centerCategoricalDim_of_braided

