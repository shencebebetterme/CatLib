/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:32:44 +08:00
-/
import CatLib.FusionCategory.Finiteness.FixedRankModules
import CatLib.FusionCategory.Finiteness.MultifusionTargets

open CatLib CategoryTheory

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*} [Category* C]
    [Category* D] [FusionCategory k C] [MultifusionCategory k D] {J : Type*}
    (F : J → C ⥤ D) [∀ j, (F j).Additive] [∀ j, (F j).Monoidal] [∀ j, (F j).Linear k] :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ e : F j ≅ F i, e.hom.IsMonoidal :=
  finite_tensorFunctors_to_multifusion k F

#check PositiveBasis.matrix_entry_le_of_symmetric_sum
#check moduleActionMultiplicity_le
#check SemisimpleModuleModel.finite_family_of_fixed_rank
#check finite_underlying_multifusion_tensorFunctors
#print axioms moduleActionMultiplicity_le
#print axioms SemisimpleModuleModel.finite_family_of_fixed_rank
#print axioms finite_underlying_multifusion_tensorFunctors
#print axioms finite_tensorFunctors_to_multifusion
