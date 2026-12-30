/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:04:47 +08:00
-/
module

import CatLib.CategoryTheory.Linear.ImageBiproduct
import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Linear Hom comparisons for arbitrary biproducts and dual pairs -/

open CategoryTheory Limits MonoidalCategory CatLib
noncomputable section

variable (k : Type*) [Semiring k] {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [Preadditive D] [Linear k D] {I J : Type*}

-- Each entry of the biproduct matrix is the indicated composite.
example (X : I → D) (Y : J → D) [HasBiproduct X] [HasBiproduct Y]
    (f : ⨁ X ⟶ ⨁ Y) (i : I) (j : J) :
    homBiproductLinearEquiv k (X i) Y (biproductHomLinearEquiv k X _ f i) j =
      (biproduct.ι X i ≫ f) ≫ biproduct.π Y j := rfl

-- The universal properties work without finiteness of either indexing type.
example (X : I → D) [HasBiproduct X] (Z : D) (f : ∀ i, Z ⟶ X i) :
    (homBiproductLinearEquiv k Z X).symm f = biproduct.lift f := rfl

example (X : I → D) [HasBiproduct X] (Z : D) (f : ∀ i, X i ⟶ Z) :
    (biproductHomLinearEquiv k X Z).symm f = biproduct.desc f := rfl

-- No additive or linear structure is imposed on the source of F.
example (F : C ⥤ D) [F.PreservesZeroMorphisms] (X : I → C) (Y : J → C)
    [HasBiproduct X] [HasBiproduct Y] [PreservesBiproduct X F] [PreservesBiproduct Y F]
    (f : F.obj (⨁ X) ⟶ F.obj (⨁ Y)) (i : I) (j : J) :
    homToImageBiproduct k F Y _ (homFromImageBiproduct k F X _ f i) j =
      F.map (biproduct.ι X i) ≫ f ≫ F.map (biproduct.π Y j) := by
  rw [homToImageBiproduct_apply,homFromImageBiproduct_apply,Category.assoc]

variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

-- Either tensor adjunction composes directly with the biproduct decomposition.
example (X : I → D) [HasBiproduct X] (Y Y' Z : D) [ExactPairing Y Y'] :
    ((⨁ X) ⊗ Y ⟶ Z) ≃ₗ[k] (∀ i, X i ⟶ Z ⊗ Y') :=
  (tensorRightHomLinearEquiv k (⨁ X) Y Y' Z).trans (biproductHomLinearEquiv k X _)

example (X : I → D) [HasBiproduct X] (Y Y' Z : D) [ExactPairing Y Y'] :
    (Y' ⊗ (⨁ X) ⟶ Z) ≃ₗ[k] (∀ i, X i ⟶ Y ⊗ Z) :=
  (tensorLeftHomLinearEquiv k (⨁ X) Y Y' Z).trans (biproductHomLinearEquiv k X _)

#print axioms homBiproductLinearEquiv
#print axioms biproductHomLinearEquiv
#print axioms homFromImageBiproduct
#print axioms homToImageBiproduct
#print axioms homFromImageBiproduct_apply
#print axioms homToImageBiproduct_apply
#print axioms tensorRightHomLinearEquiv
#print axioms tensorLeftHomLinearEquiv
