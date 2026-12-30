/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 14:02:22 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Biproduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! # Linear Hom spaces of preserved biproducts

The source only needs zero morphisms. No linearity of the functor is
required, and no other biproducts are assumed to exist in the target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits

variable (k : Type*) [Semiring k] {C B : Type*} [Category* C] [HasZeroMorphisms C]
    [Category* B] [Preadditive B] [Linear k B] (F : C ⥤ B) [F.PreservesZeroMorphisms]
    {I : Type*} (V : I → C) [HasBiproduct V] [PreservesBiproduct V F] (Y : B)

/-- Maps out of a preserved biproduct are given by their restrictions
along the images of the inclusions. -/
def homFromImageBiproduct :
    (F.obj (⨁ V) ⟶ Y) ≃ₗ[k] ((j : I) → F.obj (V j) ⟶ Y) :=
  (Linear.homCongr k (F.mapBiproduct V) (Iso.refl Y)).trans
    (biproductHomLinearEquiv k (F.obj ∘ V) Y)

@[simp] theorem homFromImageBiproduct_apply (f : F.obj (⨁ V) ⟶ Y) (i : I) :
    homFromImageBiproduct k F V Y f i = F.map (biproduct.ι V i) ≫ f := by
  change biproduct.ι (F.obj ∘ V) i ≫ (((F.mapBiproduct V).inv ≫ f) ≫ 𝟙 Y) = _
  rw [Category.comp_id,Functor.mapBiproduct_inv,biproduct.ι_desc_assoc]

/-- Maps into a preserved biproduct are given by their composites
with the images of the projections. -/
def homToImageBiproduct :
    (Y ⟶ F.obj (⨁ V)) ≃ₗ[k] ((j : I) → Y ⟶ F.obj (V j)) :=
  (Linear.homCongr k (Iso.refl Y) (F.mapBiproduct V)).trans
    (homBiproductLinearEquiv k Y (F.obj ∘ V))

@[simp] theorem homToImageBiproduct_apply (f : Y ⟶ F.obj (⨁ V)) (i : I) :
    homToImageBiproduct k F V Y f i = f ≫ F.map (biproduct.π V i) := by
  change ((𝟙 Y ≫ f) ≫ (F.mapBiproduct V).hom) ≫ biproduct.π (F.obj ∘ V) i = _
  rw [Category.id_comp,Category.assoc,Functor.mapBiproduct_hom]
  erw [biproduct.lift_π]

end CatLib
