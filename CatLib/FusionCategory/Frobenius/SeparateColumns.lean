/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:21:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnSection
public import CatLib.FusionCategory.Frobenius.FrontSection

/-! # The free degree-one columns in the two-sided bar

Place the generator on the left and the scalar on the right. This
realizes the degree-one comparison as multiplication and identifies
the free scalar action with the outside right action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
attribute [local instance] scalarTower_columns

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X U : C)
local notation "B" => total X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "T" => Bar.step (total X) (Bimod.regular (Mon.mk (total X)))
local notation "J" => Ind.yoneda (C := C)
local notation "R" => InvariantAlgebra X

def separate : R ⊗[ℂ] (U ⟶ X) →ₗ[ℂ] ((J).obj U ⟶ B ⊗ B) :=
  TensorProduct.lift {
    toFun := fun r => {
      toFun := fun f => columnsEquiv X U (generatorColumn X U f) ≫
        insert B B ≫ Invariant.right B T (scalarPoint X r)
      map_add' := by intros; rw [map_add, map_add, Preadditive.add_comp]
      map_smul' := by intros; rw [map_smul, map_smul, Linear.smul_comp]; rfl }
    map_add' := by
      intro r t
      ext f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        Invariant.right_add, Preadditive.comp_add]
    map_smul' := by
      intro c r
      ext f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        Invariant.right_smul, Linear.comp_smul, RingHom.id_apply] }

theorem separate_tmul (r : R) (f : U ⟶ X) :
    separate X U (r ⊗ₜ[ℂ] f) = columnsEquiv X U (generatorColumn X U f) ≫
      insert B B ≫ Invariant.right B T (scalarPoint X r) := rfl

theorem separate_selected (z : R ⊗[ℂ] (U ⟶ X)) :
    separate X U z ≫ B ◁ unitPart B = separate X U z := by
  induction z using TensorProduct.inductionOn with
  | tmul r f =>
    rw [separate_tmul, Bar.insert_right_scalar, Category.assoc, Category.assoc,
      ← whiskerLeft_comp, unitPart_point]
  | add _ _ h h' => rw [map_add, Preadditive.add_comp, h, h']

theorem separate_mul (z : R ⊗[ℂ] (U ⟶ X)) :
    separate X U z ≫ μ[B] = columnsEquiv X U (degreeOne X U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r f =>
    rw [separate_tmul, Bar.insert_right_scalar, degreeOne_tmul, regular_left,
      outer_left, Invariant.regular, Category.assoc, Category.assoc]
    rfl
  | add _ _ h h' => rw [map_add, Preadditive.add_comp, h, h', map_add, map_add]

theorem separate_smul (r : R) (z : R ⊗[ℂ] (U ⟶ X)) :
    separate X U (r • z) = separate X U z ≫ Invariant.right B T (scalarPoint X r) := by
  induction z using TensorProduct.inductionOn with
  | tmul t f =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, separate_tmul, separate_tmul,
      scalarPoint_mul, Invariant.right_mul, Category.assoc, Category.assoc]
  | add _ _ h h' => rw [smul_add, map_add, map_add, h, h', Preadditive.add_comp]

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
