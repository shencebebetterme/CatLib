/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:32:32 +08:00
-/
import CatLib.FusionCategory.Grading.ComponentCenterLift

/-! A faithful grading gives an actual braided action and has `O₃ = 0`. -/

open CategoryTheory MonoidalCategory CatLib BraidedAutEquivClass CategoricalGroupAction
open scoped Classical
noncomputable section

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)

attribute [local instance] FusionGrading.neutralFusionCategory

example : Lift (γ.componentCenterAction hf) := γ.componentCenterLift hf

example : (γ.picardMultiplication hf).obstruction₃ = 0 := γ.component_obstruction₃_eq_zero hf

example (g : G) (Z : Center (γ.Component 1)) (m : γ.Component g⁻¹) :
    letI := (γ.componentCenterLift hf).action
    Z.1.obj ⊗ m.obj ≅ m.obj ⊗ ((act (Center (γ.Component 1)) g).obj Z).1.obj :=
  γ.componentCrossing hf g Z m

#print axioms CatLib.crossTensorTo_compare
#print axioms CatLib.CentralTranslationComparison.exists_iso
#print axioms CatLib.BimoduleTensorProduct.exists_transport_iso
#print axioms CatLib.PicardMultiplication.inverseTranslation
#print axioms CatLib.FusionGrading.componentCrossing_product
#print axioms CatLib.FusionGrading.componentComparisons_associative
#print axioms CatLib.FusionGrading.componentCenterLift
#print axioms CatLib.FusionGrading.component_obstruction₃_eq_zero
