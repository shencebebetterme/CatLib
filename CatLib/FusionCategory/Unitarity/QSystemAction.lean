/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:20:21 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.Equivalence
public import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence
public import CatLib.TensorCategory.Condensation.DaggerAction
public import CatLib.TensorCategory.Module.FullSubcategoryLinear

/-! # The finite semisimple unitary module category of a Q-system -/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory Limits MonoidalCategory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

variable {C : Type*} [Category* C] [UFC C] {A : C} [MonObj A] (h : IsNormalizedQSystem A)
local notation "DM" => h.daggerModule.FullSubcategory

@[instance_reducible] def moduleAbelian : Abelian DM := by
  let : HasFiniteProducts DM := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence h.daggerModule.ι⟩
  exact abelianOfEquivalence h.daggerModule.ι

attribute [local instance] moduleAbelian

theorem finiteModule : FiniteAbelianCategory ℂ DM := by
  let := RightModules.finiteAbelian_of_separable ℂ A h.separable
  let : h.daggerEquivalence.functor.Linear ℂ := inferInstanceAs (h.daggerModule.ι.Linear ℂ)
  exact FiniteAbelianCategory.ofLinearEquivalence ℂ h.daggerEquivalence

theorem linearAction : LinearModuleCategory C DM ℂ := by
  let := h.finiteModule
  let := AdmitsLocallyFinite.ofExisting (C := DM) ℂ
  exact fullSubcategoryLinearModule _ ℂ h.daggerModule_action

theorem semisimpleModule (M : DM) : IsFiniteSemisimple M := by
  let : h.daggerEquivalence.functor.Additive := inferInstanceAs h.daggerModule.ι.Additive
  exact isFiniteSemisimple_of_equivalence h.daggerEquivalence
    (RightModules.semisimple_of_fusion ℂ h.separable) M

/-- The dagger modules of any normalized Q-system carry an exact
unitary action, even when the Q-system is disconnected or noncommutative. -/
theorem unitaryAction :
    letI := AdmitsFusion.ofExisting ℂ C
    letI := IsUnitaryFusion.ofExisting C
    letI := h.moduleCStar
    IsUnitaryModuleCategory C DM := by
  let := AdmitsFusion.ofExisting ℂ C
  let := IsUnitaryFusion.ofExisting C
  let := h.moduleCStar
  let : PositiveDagger DM := @CStarCategory.positiveDagger _ _ _ _ h.moduleCStar
  let := h.linearAction
  let := h.finiteModule
  exact IsUnitaryModuleCategory.ofExisting C DM h.semisimpleModule

end CatLib.IsNormalizedQSystem
