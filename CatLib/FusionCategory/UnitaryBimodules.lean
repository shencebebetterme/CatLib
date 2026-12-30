/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:09:21 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerBimoduleTensor
public import CatLib.FusionCategory.BimoduleLinear
public import CatLib.FusionCategory.Equivalence
public import CatLib.CategoryTheory.CStarSubcategory

/-! # Unitary fusion from Q-system bimodules

For a connected normalized Q-system, dagger bimodules form a unitary
fusion category. The inclusion is a linear monoidal equivalence to the
ordinary category of bimodules.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C] {A : C} [MonObj A]
  (h : IsNormalizedQSystem A) (connected : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)

local notation "DM" => h.daggerBimodule.FullSubcategory

/-- The linear tensor equivalence forgetting the dagger-module condition. -/
abbrev daggerBimoduleEquiv : DM ≌ Bimod (Mon.mk A) (Mon.mk A) :=
  h.daggerBimodule.ι.asEquivalence

/-- The unitary fusion category of dagger bimodules of a connected Q-system. -/
@[instance_reducible] def bimoduleUnitaryFusion : UnitaryFusionCategory DM := by
  have := RightModules.simple_regular_of_finrank_one ℂ A
    (RightModules.semisimple_of_fusion ℂ h.separable _) connected
  have : Nonempty (SimpleClass (RightModules A)) := ⟨SimpleClass.of (RightModules.regular A)⟩
  have irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ A h.separable connected
  letI := connectedBimoduleFusion ℂ (Mon.mk A) h.separable connected
  letI := (connectedBimoduleFusion ℂ (Mon.mk A) h.separable connected).rigid
  letI := (connectedBimoduleFusion ℂ (Mon.mk A) h.separable connected).monoidalPreadditive
  letI := bimoduleForgetLinear ℂ (Mon.mk A) h.separable irr
  letI := bimoduleForgetAdditive ℂ (Mon.mk A) h.separable irr
  let e := h.daggerBimoduleEquiv
  letI : e.functor.Monoidal := h.daggerBimoduleInclusionMonoidal
  letI : e.functor.Additive := inferInstanceAs h.daggerBimodule.ι.Additive
  letI : e.functor.Linear ℂ := inferInstanceAs (h.daggerBimodule.ι.Linear ℂ)
  letI := FusionCategory.ofMonoidalEquivalence ℂ e
  exact { toFusionCategory := inferInstance
          cstar := CStarCategory.ofFaithful h.daggerBimoduleForget (fun _ => rfl)
          unitaryMonoidal := h.unitaryBimoduleMonoidal }

end CatLib.IsNormalizedQSystem
