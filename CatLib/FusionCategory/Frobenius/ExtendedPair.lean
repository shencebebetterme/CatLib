/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:32:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeneratorAction
public import CatLib.FusionCategory.Frobenius.LocalizedAlgebra

/-! # Pairing generators after scalar extension

Transport the outer multiplication on either side of a tensor by
the degree-one comparison. These identities need no local freeness.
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

open RingExtension BaseColumns
open scoped ScalarExtension
attribute [local instance] RingExtension.linear RingExtension.monoidalLinear
variable (L : Type) [CommRing L] [Algebra (InvariantAlgebra X) L]
    [Algebra ℂ L] [IsScalarTower ℂ (InvariantAlgebra X) L]
local notation "E" => RingExtension.ofObj ℂ L
local notation "F" => ScalarExtension.of ℂ L C
local notation "a" => generatorColumn X X (𝟙 X)
local notation "m" => columnProduct X X X a a

def evalPair (V : C) : ((E) V ⟶ (E) X ⊗ (E) X) →ₗ[L] L ⊗[R] Z V :=
  (((generatorPair X V).liftBaseChange R).baseChange L).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℂ R L L (V ⟶ X ⊗ X)).symm.toLinearMap

theorem evalPair_tmul {V : C} (b : L) (f : V ⟶ X ⊗ X) :
    evalPair X L V (b ⊗ₜ[ℂ] f) = b ⊗ₜ[R] generatorPair X V f := by
  change ((generatorPair X V).liftBaseChange R).baseChange L
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℂ R L L (V ⟶ X ⊗ X)).symm
      (b ⊗ₜ[ℂ] f)) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    LinearMap.liftBaseChange_tmul, one_smul]

theorem evalPair_first {V : C} (w : V ⟶ (X ⊗ X) ⊗ X) (f : (E) (X ⊗ X) ⟶ (E) X) :
    evalPair X L V ((F).map w ≫ f ▷ (E) X) =
      (firstColumn X w a).baseChange L (evalHom X L (X ⊗ X) f) := by
  induction f using LinearTensorProduct.hom_induction with
  | add f g hf hg =>
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, map_add, hf, hg,
      map_add, map_add]
  | tmul b g =>
    change evalPair X L V (((b * 1) * 1 : L) ⊗ₜ[ℂ] (w ≫ (g ⊗ₘ 𝟙 X))) =
      (firstColumn X w a).baseChange L (comparison X L (X ⊗ X) (b ⊗ₜ[ℂ] g))
    rw [_root_.mul_one, _root_.mul_one, tensorHom_id, evalPair_tmul, comparison_tmul, LinearMap.baseChange_tmul]
    congr 1
    change (J).map (w ≫ g ▷ X) ≫ IndTensor.pair j j ≫ π =
      (J).map w ≫ twoColumns X (generatorColumn X (X ⊗ X) g) a
    rw [Functor.map_comp, Category.assoc, IndTensor.pair_pre_left_assoc,
      twoColumns, generators_pre X g]
    rfl

theorem evalPair_second {V : C} (w : V ⟶ X ⊗ (X ⊗ X)) (f : (E) (X ⊗ X) ⟶ (E) X) :
    evalPair X L V ((F).map w ≫ (E) X ◁ f) =
      (secondColumn X w a).baseChange L (evalHom X L (X ⊗ X) f) := by
  induction f using LinearTensorProduct.hom_induction with
  | add f g hf hg =>
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, map_add, hf, hg,
      map_add, map_add]
  | tmul b g =>
    change evalPair X L V (((1 * b) * 1 : L) ⊗ₜ[ℂ] (w ≫ (𝟙 X ⊗ₘ g))) =
      (secondColumn X w a).baseChange L (comparison X L (X ⊗ X) (b ⊗ₜ[ℂ] g))
    rw [_root_.mul_one, _root_.one_mul, id_tensorHom, evalPair_tmul, comparison_tmul, LinearMap.baseChange_tmul]
    congr 1
    change (J).map (w ≫ X ◁ g) ≫ IndTensor.pair j j ≫ π =
      (J).map w ≫ twoColumns X a (generatorColumn X (X ⊗ X) g)
    rw [Functor.map_comp, Category.assoc, IndTensor.pair_pre_right_assoc,
      twoColumns, generators_pre X g]
    rfl

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
