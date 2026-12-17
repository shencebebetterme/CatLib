/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:31:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BalancedPair

/-! # Generator equations before base change

Evaluate an ordinary tensor of two generators on the balanced
product, with each of the two outer actions displayed separately.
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
local notation "Z" => balancedColumn X
local notation "π" => Bimod.Hom.hom (balancedπ X)
local notation "j" => generators X
attribute [local instance] balancedModule balancedTower

local notation "a" => generatorColumn X X (𝟙 X)
local notation "m" => columnProduct X X X a a

def firstInput (z : 𝟙_ C ⟶ X ⊗ X) : X ⟶ (X ⊗ X) ⊗ X :=
  (ρ_ X).inv ≫ X ◁ z ≫ (α_ X X X).inv

def secondInput (z : 𝟙_ C ⟶ X ⊗ X) : X ⟶ X ⊗ (X ⊗ X) :=
  (λ_ X).inv ≫ z ▷ X ≫ (α_ X X X).hom

theorem left_on_point (z : 𝟙_ (Ind C) ⟶ (U).X) :
    testLeft X z = (J).map (ρ_ X).inv ≫ IndTensor.pair j z ≫ (U).actLeft := by
  change j ≫ IndTensor.rightUnitInv B ≫ IndTensor.push (𝟙 B) z ≫ (U).actLeft = _
  rw [IndTensor.rightUnitInv, IndTensor.comp_desc_assoc, Category.assoc,
    IndTensor.pair_push_assoc,
    Category.comp_id, Category.id_comp]

theorem right_on_point (z : 𝟙_ (Ind C) ⟶ (U).X) :
    testRight X z = (J).map (λ_ X).inv ≫ IndTensor.pair z j ≫ (U).actRight := by
  change j ≫ IndTensor.leftUnitInv B ≫ IndTensor.push z (𝟙 B) ≫ (U).actRight = _
  rw [IndTensor.leftUnitInv, IndTensor.comp_desc_assoc, Category.assoc,
    IndTensor.pair_push_assoc,
    Category.comp_id, Category.id_comp]

theorem generator_left (z : 𝟙_ C ⟶ X ⊗ X) :
    testLeft X (generatorPair X _ z) = firstColumn X (firstInput X z) a m := by
  have eq : IndTensor.pair j (generatorPair X _ z) =
      (J).map (X ◁ z) ≫ IndTensor.pair j (IndTensor.pair j j) ≫ B ◁ π := by
    change _ = _ ≫ _ ≫ IndTensor.push (𝟙 B) π
    rw [IndTensor.pair_push, Category.comp_id, IndTensor.pair_pre_right]
    rfl
  rw [left_on_point, eq, Category.assoc, Category.assoc, ← (balancedπ X).left_act_hom]
  change _ ≫ _ ≫ IndTensor.pair j (IndTensor.pair j j) ≫
    (IndTensor.assocInv B B B ≫ IndTensor.push (productMap X) (𝟙 B)) ≫ π =
    (J).map (firstInput X z) ≫ twoColumns X m a
  rw [Category.assoc (IndTensor.assocInv B B B), IndTensor.pair_assocInv_assoc,
    IndTensor.pair_push_assoc, Category.comp_id, twoColumns, columnsEquiv_product,
    firstInput, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

theorem generator_right (z : 𝟙_ C ⟶ X ⊗ X) :
    testRight X (generatorPair X _ z) = secondColumn X (secondInput X z) a m := by
  have eq : IndTensor.pair (generatorPair X _ z) j =
      (J).map (z ▷ X) ≫ IndTensor.pair (IndTensor.pair j j) j ≫ π ▷ B := by
    change _ = _ ≫ _ ≫ IndTensor.push π (𝟙 B)
    rw [IndTensor.pair_push, Category.comp_id, IndTensor.pair_pre_left]
    rfl
  rw [right_on_point, eq, Category.assoc, Category.assoc, ← (balancedπ X).right_act_hom]
  change _ ≫ _ ≫ IndTensor.pair (IndTensor.pair j j) j ≫
    (IndTensor.assoc B B B ≫ IndTensor.push (𝟙 B) (productMap X)) ≫ π =
    (J).map (secondInput X z) ≫ twoColumns X a m
  rw [Category.assoc (IndTensor.assoc B B B), IndTensor.pair_assoc_assoc,
    IndTensor.pair_push_assoc, Category.comp_id, twoColumns, columnsEquiv_product,
    secondInput, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

theorem generator_product {V : C} (f : V ⟶ X ⊗ X) :
    testProduct X V (generatorPair X V f) = precomp X f m := by
  apply (columnsEquiv X V).injective
  change columnsEquiv X V ((columnsEquiv X V).symm
    (((J).map f ≫ IndTensor.pair j j ≫ π) ≫ (balancedMul X).hom)) = _
  rw [LinearEquiv.apply_symm_apply, Category.assoc, Category.assoc, balancedπ_mul,
    columnsEquiv_precomp, columnsEquiv_product]
  rfl

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
