/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:28:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BalancedPoint
public import CatLib.FusionCategory.Frobenius.ClearPoint

/-! # Local equations for a point of the balanced product

Multiplication and both tests on the generators are R-linear. Their
base changes are enough to split the product up to a denominator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind bimodAbelian
    scalarTower_columns

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "T" => Bar.step (total X) (Bimod.regular (Mon.mk (total X)))
local notation "U" => balanced X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)

abbrev balancedColumn (A : C) := (J).obj A ⟶ (U).X
local notation "Z" => balancedColumn X

@[instance_reducible] def balancedModule (A : C) : Module R (Z A) :=
  Module.compHom _ (leftRep X U).toRingHom

attribute [local instance] balancedModule

theorem balanced_smul {A : C} (r : R) (z : Z A) :
    r • z = z ≫ Invariant.left B U (scalarPoint X r) := rfl

theorem balancedTower (A : C) : IsScalarTower ℂ R (Z A) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c z
  rw [balanced_smul, Algebra.algebraMap_eq_smul_one, map_smul, scalarPoint_one,
    Invariant.left_smul, Invariant.left_one, Linear.comp_smul, Category.comp_id]

def testLeft : Z (𝟙_ C) →ₗ[R] Z X where
  toFun z := generators X ≫ fromLeft B U z
  map_add' x y := by
    simp only [fromLeft, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' r z := by
    rw [RingHom.id_apply, balanced_smul, balanced_smul, fromLeft_scale, Category.assoc]

def testRight : Z (𝟙_ C) →ₗ[R] Z X where
  toFun z := generators X ≫ fromRight B U z
  map_add' x y := by
    simp only [fromRight, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' r z := by
    rw [RingHom.id_apply, balanced_smul, balanced_smul, fromRight_scale, Category.assoc]

def testProduct (A : C) : Z A →ₗ[R] ColumnModule X A where
  toFun z := (columnsEquiv X A).symm (z ≫ (balancedMul X).hom)
  map_add' x y := by rw [Preadditive.add_comp, map_add]
  map_smul' r z := by
    apply (columnsEquiv X A).injective
    rw [RingHom.id_apply, balanced_smul, LinearEquiv.apply_symm_apply,
      regular_left, outer_left, LinearEquiv.apply_symm_apply,
      Category.assoc, Invariant.left_natural, Category.assoc]

theorem splitAt_of_local_point (S : Submonoid R)
    (h : BaseColumns.GeneratedFreely X (Localization S))
    (z : Localization S ⊗[R] Z (𝟙_ C))
    (hc : (testLeft X).baseChange (Localization S) z = (testRight X).baseChange (Localization S) z)
    (hm : (testProduct X (𝟙_ C)).baseChange (Localization S) z =
      (1 : Localization S) ⊗ₜ[R] (1 : R)) : SplitAt X S := by
  obtain ⟨t,y,he,ht⟩ := clear_point S (testLeft X) (testRight X) (testProduct X (𝟙_ C)) 1 z hc hm
  apply splitAt_of_point X S h t y he
  change (columnsEquiv X (𝟙_ C)).symm (y ≫ (balancedMul X).hom) = t.val * 1 at ht
  rw [_root_.mul_one, LinearEquiv.symm_apply_eq] at ht
  exact ht

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
