/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:26:43 +08:00
-/
import CatLib.TensorCategory.Module.DirectSum

open CategoryTheory CatLib MonoidalCategory MonoidalLeftAction
open scoped CatLib.AbelianProduct CatLib.ModuleDirectSum

variable (C M N : Type*) [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

example (x : C) (m : M) (n : N) : x ⊙ₗ (m, n) = (x ⊙ₗ m, x ⊙ₗ n) := rfl

example (k : Type*) [Field k] [Abelian C] [Abelian M] [Abelian N] [Linear k C]
    [Linear k M] [Linear k N] [LinearModuleCategory C M k] [LinearModuleCategory C N k] :
    LinearModuleCategory C (M × N) k := inferInstance

example (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N) :
    IsExactModuleAction C (M × N) :=
  ModuleDirectSum.isExactModuleAction C M N hM hN

#print axioms CatLib.AbelianProduct.hasLimitsOfShape
#print axioms CatLib.AbelianProduct.hasColimitsOfShape
#print axioms CatLib.AbelianProduct.abelian
#print axioms CatLib.ModuleDirectSum.action
#print axioms CatLib.ModuleDirectSum.linearModuleCategory
#print axioms CatLib.ModuleDirectSum.isExactModuleAction
