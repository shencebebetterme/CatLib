/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:33:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExtendedPair
public import CatLib.FusionCategory.Frobenius.FiberPairing

/-! # Transporting separability to the balanced product

A separability tensor over the localized algebra satisfies both
generator equations after pairing. The product equation follows
from naturality of the degree-one comparison.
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

variable (h : GeneratedFreely X L)

theorem local_first (z : 𝟙_ C ⟶ X ⊗ X) :
    evalPair X L X ((F).map (firstInput X z) ≫ mulMap X L h ▷ (E) X) =
      (1 : L) ⊗ₜ[R] testLeft X (generatorPair X _ z) := by
  rw [evalPair_first, evalHom_mulMap, evalHom_id, product_tmul, _root_.one_mul,
    LinearMap.baseChange_tmul, generator_left]

theorem local_second (z : 𝟙_ C ⟶ X ⊗ X) :
    evalPair X L X ((F).map (secondInput X z) ≫ (E) X ◁ mulMap X L h) =
      (1 : L) ⊗ₜ[R] testRight X (generatorPair X _ z) := by
  rw [evalPair_second, evalHom_mulMap, evalHom_id, product_tmul, _root_.one_mul,
    LinearMap.baseChange_tmul, generator_right]

local notation "A" => RingExtension.ofObj ℂ L X

theorem local_left_action (z : (E) (𝟙_ C) ⟶ (E) (X ⊗ X)) :
    (testLeft X).baseChange L (evalPair X L (𝟙_ C) z) =
      evalPair X L X ((ρ_ A).inv ≫ A ◁ z ≫ (α_ A A A).inv ≫ mulMap X L h ▷ A) := by
  induction z using ScalarExtension.map_induction (K := ℂ) (L := L) (X := 𝟙_ C) (Y := X ⊗ X) with
  | add _ _ hp hq =>
    rw [map_add, map_add, hp, hq, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, map_add]
  | smul c f hf =>
    rw [map_smul, map_smul, hf, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, map_smul]
  | map f =>
    have eq : (ρ_ A).inv ≫ A ◁ (F).map f ≫ (α_ A A A).inv = (F).map (firstInput X f) := by
      rw [firstInput, Functor.map_comp, Functor.map_comp]
      have hw : A ◁ (F).map f = (F).map (X ◁ f) := by
        change (1 * 1 : L) ⊗ₜ[ℂ] (𝟙 X ⊗ₘ f) = (1 : L) ⊗ₜ[ℂ] (X ◁ f)
        rw [_root_.one_mul, id_tensorHom]
      rw [hw]
      rfl
    rw [← Category.assoc (A ◁ (F).map f), ← Category.assoc, eq, local_first]
    change (testLeft X).baseChange L (evalPair X L _ ((1 : L) ⊗ₜ[ℂ] f)) = _
    rw [evalPair_tmul, LinearMap.baseChange_tmul]

theorem local_right_action (z : (E) (𝟙_ C) ⟶ (E) (X ⊗ X)) :
    (testRight X).baseChange L (evalPair X L (𝟙_ C) z) =
      evalPair X L X ((λ_ A).inv ≫ z ▷ A ≫ (α_ A A A).hom ≫ A ◁ mulMap X L h) := by
  induction z using ScalarExtension.map_induction (K := ℂ) (L := L) (X := 𝟙_ C) (Y := X ⊗ X) with
  | add _ _ hp hq =>
    rw [map_add, map_add, hp, hq, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, map_add]
  | smul c f hf =>
    rw [map_smul, map_smul, hf, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, map_smul]
  | map f =>
    have eq : (λ_ A).inv ≫ (F).map f ▷ A ≫ (α_ A A A).hom = (F).map (secondInput X f) := by
      rw [secondInput, Functor.map_comp, Functor.map_comp]
      have hw : (F).map f ▷ A = (F).map (f ▷ X) := by
        change (1 * 1 : L) ⊗ₜ[ℂ] (f ⊗ₘ 𝟙 X) = (1 : L) ⊗ₜ[ℂ] (f ▷ X)
        rw [_root_.one_mul, tensorHom_id]
      rw [hw]
      rfl
    rw [← Category.assoc ((F).map f ▷ A), ← Category.assoc, eq, local_second]
    change (testRight X).baseChange L (evalPair X L _ ((1 : L) ⊗ₜ[ℂ] f)) = _
    rw [evalPair_tmul, LinearMap.baseChange_tmul]

theorem local_product (z : (E) (𝟙_ C) ⟶ (E) (X ⊗ X)) :
    (testProduct X (𝟙_ C)).baseChange L (evalPair X L (𝟙_ C) z) =
      evalHom X L (𝟙_ C) (z ≫ mulMap X L h) := by
  induction z using ScalarExtension.map_induction (K := ℂ) (L := L) (X := 𝟙_ C) (Y := X ⊗ X) with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, Preadditive.add_comp, map_add]
  | smul c f hf => rw [map_smul, map_smul, hf, Linear.smul_comp, map_smul]
  | map f =>
    change (testProduct X (𝟙_ C)).baseChange L (evalPair X L _ ((1 : L) ⊗ₜ[ℂ] f)) = _
    rw [evalPair_tmul, LinearMap.baseChange_tmul, generator_product, evalHom_map,
      evalHom_mulMap, evalHom_id, product_tmul, _root_.one_mul, map_tmul]

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
