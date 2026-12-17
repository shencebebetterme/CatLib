/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:09:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # Tensor products, duals and direct sums in Müger centralizers

Centralization identifies the forward crossing with the opposite inverse
crossing. The hexagon and the mate formula then give closure under tensor
products and duality. See EGNO, *Tensor Categories*, §8.20.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
namespace CatLib
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {X Y Z : C}

theorem centralizes_iff_braiding (X Y : C) :
    Centralizes X Y ↔ (β_ X Y).hom = (β_ Y X).inv := by
  change (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ ↔ _
  simp [← cancel_mono (β_ Y X).hom]

theorem Centralizes.tensor_left (hx : Centralizes X Z) (hy : Centralizes Y Z) :
    Centralizes (X ⊗ Y) Z := by
  rw [centralizes_iff_braiding] at *
  rw [braiding_tensor_left_hom, braiding_tensor_right_inv, hx, hy]

theorem Centralizes.unit_left (X : C) : Centralizes (𝟙_ C) X := by
  rw [centralizes_iff_braiding]
  simp

theorem Centralizes.dual_left {D : C} [ExactPairing X D] (h : Centralizes X Y) :
    Centralizes D Y := by
  rw [centralizes_iff_braiding, braiding_dual_mate X D Y, inverse_braiding_dual_mate X D Y,
    ← (centralizes_iff_braiding Y X).mp h.symm]

instance (S : ObjectProperty C) : (braidedCentralizer S).IsMonoidal where
  prop_unit _ _ := Centralizes.unit_left _
  prop_tensor _ _ hX hY Z hZ := (hX Z hZ).tensor_left (hY Z hZ)

/-- The full subcategory of transparent objects in a braided monoidal category. -/
abbrev MugerCenter (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :=
  (braidedCentralizer (⊤ : ObjectProperty C)).FullSubcategory

instance : SymmetricCategory (MugerCenter C) where
  symmetry X Y := ObjectProperty.hom_ext _ (X.property Y.obj trivial)

/-- If each summand centralizes an object, their biproduct does too. -/
theorem Centralizes.biproduct_right [Preadditive C] [MonoidalPreadditive C]
    {I : Type*} [Finite I] (V : I → C) [HasBiproduct V] (h : ∀ i, Centralizes X (V i)) :
    Centralizes X (⨁ V) := by
  classical
  let := Fintype.ofFinite I
  have total := (congrArg (tensorLeft X).map (biproduct.total (f := V))).trans ((tensorLeft X).map_id _)
  simp only [Functor.map_sum, Functor.map_comp] at total
  change (∑ i, X ◁ biproduct.π V i ≫ X ◁ biproduct.ι V i) = 𝟙 _ at total
  change (doubleBraiding X _).hom = _
  calc
    _ = (∑ i, X ◁ biproduct.π V i ≫ X ◁ biproduct.ι V i) ≫ (doubleBraiding X _).hom := by
      rw [total, Category.id_comp]
    _ = _ := by
      rw [Preadditive.sum_comp]
      change ∀ i, (doubleBraiding X (V i)).hom = 𝟙 _ at h
      simp only [Category.assoc, ← doubleBraiding_naturality_right, h, Category.id_comp]
      exact total

end CatLib
