/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:55:58 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Equivalence

/-! # The tensorator and unit of Schauenburg’s equivalence on carriers -/

@[expose] public section
noncomputable section
namespace CatLib.Schauenburg
open CategoryTheory Category MonoidalCategory Limits Functor.LaxMonoidal
open CentralStrength MonoidalEM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (M : C) [MonObj M] [CentralMonObj M] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

attribute [local instance] tensorExact monoidalMonad invertible canonical exact_monad
  CentralMonObj.monoidal CentralMonObj.forgetLaxMonoidal modelMonoidal
open FusionCenter CentralLocal

local notation "D" => CategoryTheory.Equivalence.functor (model M)
local notation "V" => forgetModel M
local notation "Z" => mapEquivalence (CategoryTheory.Equivalence.functor (model M))
local notation "L" => liftAlgebra M

theorem change_tensor (X Y : Center (RightModules M)) :
    (V).map (μ (Z) X Y).f = (V).map (μ (D) X.1 Y.1) := by
  change (V).map (𝟙 _ ≫ μ (D) X.1 Y.1) = _
  rw [id_comp]

theorem change_unit :
    (V).map (ε (Z)).f = (λ_ M).hom := by
  change (V).map (𝟙 _ ≫ ε (D)) = _
  rw [id_comp]
  rfl

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable [PreservesColimitsOfShape WalkingParallelPair (Center.forget C)]
local notation "F" => CategoryTheory.Equivalence.functor (BraidedEquivalence.equiv (moduleEquivalence M))
local notation "G" => CategoryTheory.Equivalence.functor (BraidedEquivalence.equiv (fromModel M))

section
attribute [-instance] CentralMonObj.monoidal CentralMonObj.forgetLaxMonoidal
attribute [local instance] monoidal free MonoidalEM.forget adjunction projection

theorem fromModel_tensor (X Y : Center (MonadModel M)) :
    (RightModules.tensorQuotient ((G).obj X).obj ((G).obj Y).obj).f ≫
      (μ (G) X Y).hom.f.f = μ (V) X.1 Y.1 := by
  have h := congrArg Center.Hom.f (tensor_fac M X Y)
  rw [Center.comp_f, induced_tensor] at h
  exact h

theorem fromModel_unit : (ε (G)).hom.f.f = (λ_ M).inv :=
  unitArrow_f M

end

/-- The strong tensorator is the isomorphism of the two balancing quotients. -/
theorem module_tensor (X Y : Center (RightModules M)) :
    (RightModules.tensorQuotient ((F).obj X).obj ((F).obj Y).obj).f ≫
      (μ (F) X Y).hom.f.f = CentralMonObj.tensorQuotient X.1 Y.1 := by
  change (RightModules.tensorQuotient ((G).obj ((Z).obj X)).obj ((G).obj ((Z).obj Y)).obj).f ≫
    (μ ((Z) ⋙ (G)) X Y).hom.f.f = _
  rw [comp_μ]
  change _ ≫ (μ (G) _ _).hom.f.f ≫ ((G).map (μ (Z) X Y)).hom.f.f = _
  rw [← assoc, fromModel_tensor]
  erw [fromModel_map M (μ (Z) X Y), change_tensor]
  exact model_tensor M X.1 Y.1

/-- The regular module is carried to the central regular module by the identity. -/
theorem module_unit : (ε (F)).hom.f.f = 𝟙 M := by
  change (ε ((Z) ⋙ (G))).hom.f.f = _
  rw [comp_ε]
  change (ε (G)).hom.f.f ≫ ((G).map (ε (Z))).hom.f.f = _
  rw [fromModel_unit]
  erw [fromModel_map M (ε (Z)), change_unit, Iso.inv_hom_id]
  rfl

end CatLib.Schauenburg
