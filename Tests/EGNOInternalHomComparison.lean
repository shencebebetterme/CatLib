/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:02:37 +08:00
-/
import CatLib.TensorCategory.Module.InternalHomComparison

/-! EGNO 7.12.28 with independent choices of the two internal Homs. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open CatLib.DualModuleCategory
open scoped MonoidalLeftAction

variable (k : Type*) [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C] (exactM : IsExactModuleAction C M) (X Y Z : M)

example [RightRigidCategory (DualModuleCategory C M k)] {K : DualModuleCategory C M k}
    [HasLeftDual K] {U : C} (h : ModuleInternalHom (DualModuleCategory C M k) Z X K)
    (c : ModuleInternalHom C X Y U) :
    U ⊙ₗ Z ≅ (ᘁK : DualModuleCategory C M k) ⊙ₗ Y :=
  internalHomComparison k h exactM c

example [FiniteAbelianCategory k M] :
    letI := RightExactModuleFunctor.dualRigid k exactM
    ∃ (U : C) (K : DualModuleCategory C M k), Nonempty (ModuleInternalHom C X Y U) ∧
      Nonempty (ModuleInternalHom (DualModuleCategory C M k) Z X K) ∧
      Nonempty (U ⊙ₗ Z ≅ (ᘁK : DualModuleCategory C M k) ⊙ₗ Y) :=
  exists_internalHomComparison k exactM X Y Z

#print axioms rankOneCorepresentableBy
#print axioms dualInternalHom
#print axioms rankOneIsoDual
#print axioms rankOneIsoDual_comm
#print axioms internalHomComparisonOfAdjunction
#print axioms internalHomComparison
#print axioms exists_internalHomComparison
