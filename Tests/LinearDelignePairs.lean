/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:36:38 +08:00
-/
import CatLib.FusionCategory.Deligne.BraidedLift
import CatLib.TensorCategory.Deligne.BraidedPairs
import CatLib.CategoryTheory.Abelian.DeligneProduct.LinearLift
import CatLib.CategoryTheory.Linear.TensorLift

/-! # Bilinearity, linear extension and the canonical Deligne presentation -/

open CategoryTheory MonoidalCategory CatLib CatLib.DeligneTensorProduct
open scoped TensorProduct
noncomputable section

section LinearExtension
variable {R : Type*} [CommRing R]
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    [Linear R C] [Linear R D] [Linear R E]
    {F : C × D ⥤ E} (h : LinearTensorProduct.IsBilinear F R)

example : LinearTensorProduct.exterior R C D ⋙ h.lift ≅ F := h.exteriorIso

example (X Y : LinearTensorProduct R C D) (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) :
    h.lift.map (LinearTensorProduct.pure (X := X) (Y := Y) f g) = F.map (Prod.mkHom f g) :=
  h.lift_tmul (X := X) (Y := Y) f g

example {Z Z' : C × D} (f : Z ⟶ Z') :
    (purePairs R C D).map f PUnit.unit PUnit.unit = f.1 ⊗ₜ[R] f.2 :=
  purePairs_map R C D f _ _

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalPreadditive E]
    [MonoidalLinear R C] [MonoidalLinear R D]

example [F.Monoidal] : h.lift.Monoidal := inferInstance

example [BraidedCategory C] [BraidedCategory D] :
    TensorCategory.IsProdBraided (purePairs R C D) := isProdBraided_purePairs R C D

end LinearExtension

section Deligne
universe v
variable (k : Type*) [Field k] (C D : Type*) [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

example (p q : LinearTensorProduct k C D) :
    Function.Bijective ((isDeligneProduct_purePairs k C D).isBilinear.lift.map : (p ⟶ q) → _) :=
  (isDeligneProduct_purePairs k C D).bijective_linearLift_map p q

end Deligne

section BraidedExtension
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C D E : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    (H : RightExactBilinearFunctor k C D E)

example : Mat_.lift H.isBilinear.lift ≅ ((ofFusion k C D).lift H).obj := matrixLiftIso H

example [H.obj.Braided] : H.isBilinear.lift.Braided := inferInstance

-- Forgetting the braiding recovers exactly the original tensor lift.
example [H.obj.Braided] : (braidedLift H).toMonoidal = monoidalLift H := rfl

end BraidedExtension

#print axioms matrixLiftIso
#print axioms LinearTensorProduct.IsBilinear.of_separate
#print axioms LinearTensorProduct.IsBilinear.iff_tmul
#print axioms LinearTensorProduct.IsBilinear.exteriorIso
#print axioms isDeligneProduct_purePairs
#print axioms isProdBraided_purePairs
#print axioms purePairs_μ
#print axioms TensorCategory.IsDeligneProduct.bijective_linearLift_map
