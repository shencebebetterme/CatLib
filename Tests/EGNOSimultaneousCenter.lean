/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:33:04 +08:00
-/
import CatLib.TensorCategory.Module.PairCenter

open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.DualModuleCategory

universe u v
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Abelian (DualModuleCategory C M k)] [Linear k (DualModuleCategory C M k)]
    [LinearModuleCategory C M k]
    {E : Type*} [Category* E] [FiniteMultitensorCategory k E]
    [MonoidalLeftAction E M] [LinearModuleCategory E M k]
    (T : DeligneTensorProduct.{v,u} k C (DualModuleCategory C M k) E) [T.tensor.obj.Monoidal]
    (r : SimultaneousAction T.tensor.obj)
    (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M)

include T r ex hf in
example : ∃ e : DualModuleCategory E M k ≌ Center C,
    Nonempty e.functor.Monoidal ∧ e.functor.Linear k :=
  ⟨SimultaneousAction.dualCenterEquivalence T r ex hf, ⟨inferInstance⟩, inferInstance⟩

#print axioms SimultaneousAction.dualBimoduleEquivalence
#print axioms SimultaneousAction.dualCenterEquivalence
#print axioms PairEvaluation.extension_monoidal
#print axioms PairEvaluation.simultaneous
#print axioms PairEvaluation.linearModule
#print axioms deligneCenterEquivalence
#print axioms deligneCenterEquivalence_tensor
