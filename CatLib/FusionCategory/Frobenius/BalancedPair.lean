/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:30:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BalancedEquations

/-! # Two columns in the balanced product

Pointwise pairing followed by projection is linear over the invariant
ring in each variable. The second variable uses the balancing relation.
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

variable {A D V : C}

def twoColumns (x : ColumnModule X A) (y : ColumnModule X D) : Z (A ⊗ D) :=
  IndTensor.pair (columnsEquiv X A x) (columnsEquiv X D y) ≫ π

theorem twoColumns_tensor (x : ColumnModule X A) (y : ColumnModule X D) :
    twoColumns X x y = IndTensor.pair (𝟙 ((J).obj A)) (𝟙 ((J).obj D)) ≫
      (columnsEquiv X A x ⊗ₘ columnsEquiv X D y) ≫ π := by
  change _ = _ ≫ IndTensor.push (columnsEquiv X A x) (columnsEquiv X D y) ≫ _
  rw [IndTensor.pair_push_assoc, Category.id_comp, Category.id_comp]
  rfl

theorem twoColumns_scale_left (x : ColumnModule X A) (y : ColumnModule X D) (r : R) :
    twoColumns X (r • x) y = r • twoColumns X x y := by
  rw [balanced_smul, twoColumns, twoColumns, regular_left, outer_left,
    Category.assoc, ← Invariant.left_natural, Bar.left_step]
  change _ = _ ≫ IndTensor.push (Invariant.left B P (scalarPoint X r)) (𝟙 B) ≫ _
  rw [IndTensor.pair_push_assoc, Category.comp_id]

theorem twoColumns_scale_right (x : ColumnModule X A) (y : ColumnModule X D) (r : R) :
    twoColumns X x (r • y) = r • twoColumns X x y := by
  rw [balanced_smul, twoColumns, twoColumns, regular_left, outer_left, Invariant.regular,
    Category.assoc, balanced_actions, ← Invariant.right_natural, Bar.right_step]
  change _ = _ ≫ IndTensor.push (𝟙 B) (Invariant.right B P (scalarPoint X r)) ≫ _
  rw [IndTensor.pair_push_assoc, Category.comp_id]

def firstColumn (f : V ⟶ A ⊗ D) (y : ColumnModule X D) :
    ColumnModule X A →ₗ[R] Z V where
  toFun x := (J).map f ≫ twoColumns X x y
  map_add' x x' := by
    simp only [twoColumns_tensor, map_add, MonoidalPreadditive.add_tensor,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r x := by
    rw [RingHom.id_apply, twoColumns_scale_left, balanced_smul, balanced_smul, Category.assoc]

def secondColumn (f : V ⟶ A ⊗ D) (x : ColumnModule X A) :
    ColumnModule X D →ₗ[R] Z V where
  toFun y := (J).map f ≫ twoColumns X x y
  map_add' y y' := by
    simp only [twoColumns_tensor, map_add, MonoidalPreadditive.tensor_add,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r y := by
    rw [RingHom.id_apply, twoColumns_scale_right, balanced_smul, balanced_smul, Category.assoc]

def generatorPair (V : C) : (V ⟶ X ⊗ X) →ₗ[ℂ] Z V where
  toFun f := (J).map f ≫ IndTensor.pair j j ≫ π
  map_add' _ _ := by rw [Functor.map_add, Preadditive.add_comp]
  map_smul' _ _ := by rw [Functor.map_smul, Linear.smul_comp]; rfl

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
