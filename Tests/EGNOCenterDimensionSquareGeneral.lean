/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:53:41 +08:00
-/
import CatLib.FusionCategory.Center.IntrinsicDimensionActions
import CatLib.FusionCategory.Center.DualDimension

/-! The center square and Morita invariance without choices of pivotal structures,
and center dimensions for arbitrary finite grading and action groups. -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
attribute [local instance] centerRigid FusionCategory.center
universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type v} [Category.{w} C] [FusionCategory k C]

example (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 :=
  center_dimension_square s t

#check AreCategoricallyMoritaEquivalent.categoricalDim
#check DualModuleCategory.globalCategoricalDim
#check FusionGrading.centerCategoricalDim_of_faithful
#check CatLib.EquivariantObject.centerCategoricalDim_of_action
#print axioms CatLib.EquivariantObject.centerCategoricalDim_eq_card_sq_mul
#print axioms FusionCenter.center_dimension_square
#print axioms AreCategoricallyMoritaEquivalent.categoricalDim
#print axioms DualModuleCategory.globalCategoricalDim
#print axioms FusionGrading.centerCategoricalDim_of_faithful
#print axioms CatLib.EquivariantObject.centerCategoricalDim_of_action

#print axioms FusionGrading.centerIntrinsicDim_of_faithful
