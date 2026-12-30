/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 13:57:21 +08:00
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Hom spaces of a biproduct in a linear category

The two equivalences use the universal properties of an existing
biproduct, so its indexing type need not be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits

variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {ι : Type*}

/-- Projection onto the summands identifies a map into a biproduct with
a family of maps into its factors. -/
def homBiproductLinearEquiv (Z : C) (V : ι → C) [HasBiproduct V] :
    (Z ⟶ ⨁ V) ≃ₗ[k] ((i : ι) → Z ⟶ V i) where
  toFun f i := f ≫ biproduct.π V i
  invFun f := biproduct.lift f
  left_inv f := by ext i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

/-- Restriction along the inclusions identifies maps from a biproduct
with families of maps from its summands. -/
def biproductHomLinearEquiv (V : ι → C) [HasBiproduct V] (Z : C) :
    (⨁ V ⟶ Z) ≃ₗ[k] ((i : ι) → V i ⟶ Z) where
  toFun f i := biproduct.ι V i ≫ f
  invFun f := biproduct.desc f
  left_inv f := by apply biproduct.hom_ext'; intro i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

end CatLib
