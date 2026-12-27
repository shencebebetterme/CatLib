/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:39:08 +08:00
-/
import CatLib.FusionCategory.Center.Indecomposable

open CategoryTheory MonoidalCategory Limits CatLib CatLib.FusionCenter
open scoped CatLib.SerreSubcategory
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C]
    (hc : IsIndecomposableMultitensorCategory C) (nz : ∃ X : C, ¬ IsZero X) :
    Simple (𝟙_ (Center C)) ∧ IsFusionCategory k (Center C) ∧
      IsMugerNondegenerate (Center C) := by
  obtain ⟨hf, nd⟩ := fusion_center_of_indecomposable k hc nz
  let := FusionCategory.ofExisting k (Center C)
  exact ⟨FusionCategory.simpleUnit k, hf, nd⟩

#print axioms CatLib.FusionCenter.fusion_center_of_indecomposable
