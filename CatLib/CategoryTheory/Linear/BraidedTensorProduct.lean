/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:30:02 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.CategoryTheory.Monoidal.BraidedProduct

/-! # Braiding the linear tensor product

The crossing on pairs is the pure tensor `c(X,X') ⊗ₜ c(Y,Y')`. Naturality
extends from pure arrows by additivity, over any commutative base ring.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
open scoped TensorProduct
namespace CatLib.LinearTensorProduct
variable {R : Type*} [CommRing R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear R C] [MonoidalLinear R D] [BraidedCategory C] [BraidedCategory D]
local notation "L" => LinearTensorProduct R C D

instance : BraidedCategory L where
  braiding X Y := pureIso (β_ X.left Y.left) (β_ X.right Y.right)
  braiding_naturality_right X Y Z f := by
    induction f using hom_induction with
    | tmul a b =>
      change (((𝟙 X.left ⊗ₘ a) ≫ (β_ X.left Z.left).hom) ⊗ₜ[R]
        ((𝟙 X.right ⊗ₘ b) ≫ (β_ X.right Z.right).hom)) = _
      simp only [id_tensorHom, braiding_naturality_right, ← tensorHom_id]
      rfl
    | add _ _ i j =>
      simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, i, j]
  braiding_naturality_left {X Y} f Z := by
    induction f using hom_induction with
    | tmul a b =>
      change (((a ⊗ₘ 𝟙 Z.left) ≫ (β_ Y.left Z.left).hom) ⊗ₜ[R]
        ((b ⊗ₘ 𝟙 Z.right) ≫ (β_ Y.right Z.right).hom)) = _
      simp only [tensorHom_id, braiding_naturality_left, ← id_tensorHom]
      rfl
    | add _ _ i j =>
      simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, i, j]
  hexagon_forward X Y Z := by
    change ((α_ X.left Y.left Z.left).hom ≫ (β_ X.left (Y.left ⊗ Z.left)).hom ≫ (α_ _ _ _).hom) ⊗ₜ[R]
      ((α_ X.right Y.right Z.right).hom ≫ (β_ X.right (Y.right ⊗ Z.right)).hom ≫ (α_ _ _ _).hom) = _
    simp only [hexagon_forward, ← tensorHom_id, ← id_tensorHom]
    rfl
  hexagon_reverse X Y Z := by
    change ((α_ X.left Y.left Z.left).inv ≫ (β_ (X.left ⊗ Y.left) Z.left).hom ≫ (α_ _ _ _).inv) ⊗ₜ[R]
      ((α_ X.right Y.right Z.right).inv ≫ (β_ (X.right ⊗ Y.right) Z.right).hom ≫ (α_ _ _ _).inv) = _
    simp only [hexagon_reverse, ← tensorHom_id, ← id_tensorHom]
    rfl

attribute [local instance] productBraiding

instance : (exterior R C D).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ (exterior R C D |>.obj X) (exterior R C D |>.obj Y)).hom =
      (β_ _ _).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end CatLib.LinearTensorProduct
