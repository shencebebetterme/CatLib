/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:39:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.FusionCategory.Pointed.GradedPresentation
public import CatLib.GroupTheory.PreMetricForm
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # The quadratic form of a pointed braided category

The self-crossing and the double crossing are scalar on tensor products
of invertible simples. The hexagons give their multiplication laws before
one passes to isomorphism classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding

open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A double crossing acts by b precisely when one crossing is b times
the inverse of the other. -/
theorem crossing_of_double {X Y : C} {b : k}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = b • 𝟙 _) :
    (β_ X Y).hom = b • (β_ Y X).inv := by
  simpa [Linear.smul_comp] using congrArg (· ≫ (β_ Y X).inv) h

/-- Multiplicativity of monodromy in the first variable. -/
theorem double_tensor (X Y Z : C) (b d : k)
    (hx : (β_ X Z).hom = b • (β_ Z X).inv)
    (hy : (β_ Y Z).hom = d • (β_ Z Y).inv) :
    (β_ (X ⊗ Y) Z).hom = (b*d) • (β_ Z (X ⊗ Y)).inv := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_inv, hx, hy]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul, Linear.smul_comp, smul_smul, mul_comm b d]

/-- Self-braiding on X ⊗ Y is the product of the two self-braidings and
the monodromy of X and Y. -/
theorem self_tensor (X Y : C) (p q b : k)
    (hx : (β_ X X).hom = p • 𝟙 _) (hy : (β_ Y Y).hom = q • 𝟙 _)
    (hb : (β_ Y X).hom = b • (β_ X Y).inv) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom = (p*q*b) • 𝟙 _ := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom,
    hx, hy, hb]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    whiskerLeft_id, id_whiskerRight, Linear.comp_smul, Linear.smul_comp, smul_smul,
    Category.id_comp, mul_left_comm, mul_comm]
  congr 1
  let e := (α_ X Y (X ⊗ Y)) ≪≫ whiskerLeftIso X (α_ Y X Y).symm
  let f := whiskerLeftIso X (whiskerRightIso (β_ X Y) Y)
  calc
    _ = e.hom ≫ f.inv ≫ f.hom ≫ e.inv := by
      change _ = ((α_ X Y (X ⊗ Y)).hom ≫ X ◁ (α_ Y X Y).inv) ≫
        X ◁ ((β_ X Y).inv ▷ Y) ≫ X ◁ ((β_ X Y).hom ▷ Y) ≫
          (X ◁ (α_ Y X Y).hom ≫ (α_ X Y (X ⊗ Y)).inv)
      monoidal
    _ = _ := by simp

end CatLib.PointedBraiding
