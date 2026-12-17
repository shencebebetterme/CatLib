/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:06:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColumnBaseChange
public import CatLib.FusionCategory.Frobenius.RingExtension

/-! # The localized braid coinvariant algebra on the degree-one object

When the degree-one maps are bijective after base change, the free
object on the generators represents all column modules. Transporting
their unit and product gives a braided commutative algebra object in
CatLib's scalar extension. This construction works in particular over
the local ring at a closed point.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory BraidedCategory RingExtension
open scoped TensorProduct ScalarExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
attribute [local instance] RingExtension.linear RingExtension.monoidalLinear

namespace BaseColumns
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (L : Type*) [CommRing L] [Algebra (InvariantAlgebra X) L]
    [Algebra ℂ L] [IsScalarTower ℂ (InvariantAlgebra X) L] {U V : C}

local notation "R" => InvariantAlgebra X
local notation "T" => fun Y => L ⊗[R] ColumnModule X Y
local notation "J" => RingExtension.ofObj ℂ L
local notation "j" => ScalarExtension.of ℂ L C

def evalHom (U : C) : ((J) U ⟶ (J) X) →ₗ[L] (T) U := comparison X L U

theorem evalHom_id :
    evalHom X L X (𝟙 ((J) X)) = (1 : L) ⊗ₜ[R] generatorColumn X X (𝟙 X) :=
  comparison_tmul X L 1 (𝟙 X)

theorem evalHom_map (u : U ⟶ V) (f : (J) V ⟶ (J) X) :
    evalHom X L U ((j).map u ≫ f) = map X L u (evalHom X L V f) := by
  induction f using LinearTensorProduct.hom_induction with
  | add f g h k => rw [Preadditive.comp_add, map_add, h, k, map_add, map_add]
  | tmul a x =>
    change comparison X L U ((a * 1 : L) ⊗ₜ[ℂ] (u ≫ x)) =
      map X L u (comparison X L V (a ⊗ₜ[ℂ] x))
    rw [mul_one, comparison_tmul, comparison_tmul, map_tmul, generator_precomp]

omit [BraidedCategory C] in
private theorem map_comp_id (u : U ⟶ V) :
    (show (J) U ⟶ (J) V from (j).map u) ≫ 𝟙 ((J) V) = (j).map u :=
  Category.comp_id (X := (J) U) (Y := (J) V) ((j).map u)

variable (h : GeneratedFreely X L)

def equivalence (U : C) : ((J) U ⟶ (J) X) ≃ₗ[L] (T) U :=
  LinearEquiv.ofBijective (evalHom X L U) (comparison_bijective X L h U)

def unitMap : 𝟙_ (ScalarExtension ℂ L C) ⟶ (J) X :=
  (equivalence X L h (𝟙_ C)).symm (1 ⊗ₜ[R] 1)

def mulMap : (J) X ⊗ (J) X ⟶ (J) X :=
  (equivalence X L h (X ⊗ X)).symm
    (product X L X X (evalHom X L X (𝟙 _)) (evalHom X L X (𝟙 _)))

theorem evalHom_unitMap : evalHom X L (𝟙_ C) (unitMap X L h) = 1 ⊗ₜ[R] 1 :=
  (equivalence X L h (𝟙_ C)).apply_symm_apply _

theorem evalHom_mulMap : evalHom X L (X ⊗ X) (mulMap X L h) =
    product X L X X (evalHom X L X (𝟙 _)) (evalHom X L X (𝟙 _)) :=
  (equivalence X L h (X ⊗ X)).apply_symm_apply _

theorem comparison_unitMap : comparison X L (𝟙_ C) (unitMap X L h) = 1 ⊗ₜ[R] 1 :=
  evalHom_unitMap X L h

theorem comparison_mulMap : comparison X L (X ⊗ X) (mulMap X L h) =
    1 ⊗ₜ[R] columnProduct X X X (generatorColumn X X (𝟙 X)) (generatorColumn X X (𝟙 X)) := by
  change evalHom X L (X ⊗ X) (mulMap X L h) = _
  rw [evalHom_mulMap, evalHom_id, product_tmul, one_mul]

theorem evalHom_product (u : (J) U ⟶ (J) X) (v : (J) V ⟶ (J) X) :
    evalHom X L (U ⊗ V) ((u ⊗ₘ v) ≫ mulMap X L h) =
      product X L U V (evalHom X L U u) (evalHom X L V v) := by
  induction u using ScalarExtension.map_induction (K := ℂ) (L := L) (X := U) (Y := X) with
  | add _ _ a b =>
    rw [MonoidalPreadditive.add_tensor, Preadditive.add_comp, map_add, a, b, map_add,
      map_add, LinearMap.add_apply]
  | smul c f a =>
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, ← MonoidalCategory.tensorHom_def, Linear.smul_comp, map_smul, a,
      map_smul, map_smul, LinearMap.smul_apply]
  | map f =>
    induction v using ScalarExtension.map_induction (K := ℂ) (L := L) (X := V) (Y := X) with
    | add _ _ a b =>
      rw [MonoidalPreadditive.tensor_add, Preadditive.add_comp, map_add, a, b, map_add, map_add]
    | smul c g a =>
      rw [MonoidalCategory.tensorHom_def', MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, ← MonoidalCategory.tensorHom_def', Linear.smul_comp, map_smul, a,
        map_smul, map_smul]
    | map g =>
      have eq : (j).map f ⊗ₘ (j).map g = (j).map (f ⊗ₘ g) := by
        change (1 * 1 : L) ⊗ₜ[ℂ] (f ⊗ₘ g) = (1 : L) ⊗ₜ[ℂ] (f ⊗ₘ g)
        rw [one_mul]
      rw [eq, evalHom_map, evalHom_mulMap, ← naturality, ← evalHom_map, ← evalHom_map,
        map_comp_id, map_comp_id]

theorem mulMap_braided :
    (β_ ((J) X) ((J) X)).hom ≫ mulMap X L h = mulMap X L h := by
  apply (show Function.Injective (evalHom X L (X ⊗ X)) from
    (comparison_bijective X L h _).injective)
  change evalHom X L (X ⊗ X) ((j).map (β_ X X).hom ≫ _) = _
  rw [evalHom_map, evalHom_mulMap, ← braid]

theorem unitMap_mulMap : unitMap X L h ▷ (J) X ≫ mulMap X L h = (λ_ ((J) X)).hom := by
  apply (show Function.Injective (evalHom X L (𝟙_ C ⊗ X)) from
    (comparison_bijective X L h _).injective)
  rw [← tensorHom_id, evalHom_product, evalHom_unitMap, unit, ← evalHom_map, map_comp_id]
  rfl

theorem mulMap_unitMap : (J) X ◁ unitMap X L h ≫ mulMap X L h = (ρ_ ((J) X)).hom := by
  rw [← mulMap_braided, braiding_naturality_right_assoc, unitMap_mulMap, braiding_leftUnitor]

theorem mulMap_assoc :
    mulMap X L h ▷ (J) X ≫ mulMap X L h =
      (α_ ((J) X) ((J) X) ((J) X)).hom ≫ (J) X ◁ mulMap X L h ≫ mulMap X L h := by
  apply (show Function.Injective (evalHom X L ((X ⊗ X) ⊗ X)) from
    (comparison_bijective X L h _).injective)
  change _ = evalHom X L _ ((j).map (α_ X X X).hom ≫ _)
  rw [evalHom_map, ← tensorHom_id, ← id_tensorHom, evalHom_product, evalHom_product,
    evalHom_mulMap, assoc]

@[instance_reducible] def monObj : MonObj ((J) X) where
  one := unitMap X L h
  mul := mulMap X L h
  one_mul := unitMap_mulMap X L h
  mul_one := mulMap_unitMap X L h
  mul_assoc := mulMap_assoc X L h

theorem isComm : letI := monObj X L h; IsCommMonObj ((J) X) := by
  let := monObj X L h
  exact ⟨mulMap_braided X L h⟩

end BaseColumns

end CatLib.Frobenius.BraidCoinvariants
