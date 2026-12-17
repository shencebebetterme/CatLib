/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:39:18 +08:00
-/
module

public import CatLib.CategoryTheory.RetractImage
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Essential images and finite resolutions of the identity

Given a resolution `∑ j, i j ≫ r j = 𝟙 X` through objects in the
image of `F`, form the biproduct of the chosen lifts in the source.
The mapped inclusions and projections exhibit `X` as a retract of
its image. This works even if the target has no finite biproducts.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]

/-- Assemble the maps `i j` into a section of the sum of the
projections followed by `r j`. The only biproduct used is `⨁ Z`. -/
def resolutionRetract [HasZeroMorphisms C] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {J : Type*} [Fintype J] (Z : J → C) [HasBiproduct Z] {X : D}
    (i : ∀ j, X ⟶ F.obj (Z j)) (r : ∀ j, F.obj (Z j) ⟶ X)
    (total : ∑ j, i j ≫ r j = 𝟙 X) : Retract X (F.obj (⨁ Z)) where
  i := ∑ j, i j ≫ F.map (biproduct.ι Z j)
  r := ∑ j, F.map (biproduct.π Z j) ≫ r j
  retract := by
    have proj (j : J) :
        (∑ k, i k ≫ F.map (biproduct.ι Z k)) ≫ F.map (biproduct.π Z j) = i j := by
      rw [Preadditive.sum_comp, Finset.sum_eq_single j]
      · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
      · intro k _ h
        rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne Z h, F.map_zero, comp_zero]
      · simp
    rw [Preadditive.comp_sum]
    simp_rw [← Category.assoc, proj]
    exact total

/-- A fully faithful additive functor out of an idempotent complete
category with finite biproducts contains every object `X` admitting
a finite identity resolution `∑ j, i j ≫ r j = 𝟙 X` through its
essential image. -/
theorem mem_essImage_of_resolution [Preadditive C] [IsIdempotentComplete C]
    [HasFiniteBiproducts C] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    {n : ℕ} {X : D} (Y : Fin n → D) (i : ∀ j, X ⟶ Y j) (r : ∀ j, Y j ⟶ X)
    (total : ∑ j, i j ≫ r j = 𝟙 X) (h : ∀ j, F.essImage (Y j)) : F.essImage X := by
  let Z : Fin n → C := fun j => (h j).witness
  let e : ∀ j, F.obj (Z j) ≅ Y j := fun j => (h j).getIso
  refine mem_essImage_of_retract (Functor.FullyFaithful.ofFullyFaithful F)
    (resolutionRetract F Z (fun j => i j ≫ (e j).inv) (fun j => (e j).hom ≫ r j) ?_)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, total]

end CatLib.TwoCategory
