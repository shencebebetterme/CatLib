/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:18:38 +08:00
-/
import CatLib.FusionCategory.DeligneProduct

/-! EGNO 4.6.2. No simplicity condition on the two units is needed. -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.DeligneTensorProduct

noncomputable section
universe u

variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1))
  [Category.{u} C] [Category.{u} D]

section Multifusion

variable [MultifusionCategory k C] [MultifusionCategory k D]

attribute [local instance] multifusionProductCategory

local notation "Q" => FusionProduct k C D
local notation "T" => ofMultifusionMatrix k C D

example : IsMultifusionCategory k Q := inferInstance

example : (T).tensor.obj.Monoidal := inferInstance

example : (ofMultifusionExteriorIso k C D).symm.hom.IsMonoidal := inferInstance

example (X X' : C) (Y Y' : D) :
    (T).tensor.obj.obj (X, Y) ⊗ (T).tensor.obj.obj (X', Y') ≅
      (T).tensor.obj.obj (X ⊗ X', Y ⊗ Y') :=
  Functor.Monoidal.μIso _ _ _

example : 𝟙_ Q ≅ (T).tensor.obj.obj (𝟙_ C, 𝟙_ D) :=
  Functor.Monoidal.εIso _

-- The universal comparison identifies the exterior products in the two models.
example : (T).tensor.obj ⋙ ((T).comparison (ofMultifusion k C D)).functor ≅
    (ofMultifusion k C D).tensor.obj :=
  (T).comparisonTensorIso _

end Multifusion

section Fusion

variable [FusionCategory k C] [FusionCategory k D]

attribute [local instance] fusionProductCategory

example : ofFusion k C D = ofMultifusionMatrix k C D := rfl

example : (ofFusion k C D).tensor.obj.Monoidal := inferInstance

end Fusion

#print axioms CatLib.DeligneTensorProduct.multifusionProductCategory
#print axioms CatLib.DeligneTensorProduct.ofMultifusionMatrix
#print axioms CatLib.DeligneTensorProduct.ofMultifusionExteriorIso
#print axioms CatLib.DeligneTensorProduct.ofMultifusionExteriorMonoidal
#print axioms CatLib.DeligneTensorProduct.ofMultifusionExteriorIso_isMonoidal
#print axioms CatLib.DeligneTensorProduct.fusionProductCategory
#print axioms CatLib.DeligneTensorProduct.ofFusion
