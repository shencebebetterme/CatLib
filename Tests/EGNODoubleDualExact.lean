/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:00:23 +08:00
-/
import CatLib.TensorCategory.Module.DoubleDualExact

open CatLib CategoryTheory MonoidalCategory
open CatLib.DualModuleCategory

universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{z} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

example (hf : IsFaithfulModuleCategory C M) :
    (doubleDualAction k C M).IsEquivalence ∧ Nonempty (doubleDualAction k C M).Monoidal ∧
    (doubleDualAction k C M).Linear k :=
  ⟨doubleDualIsEquivalenceOfFaithful k hf, ⟨inferInstance⟩, inferInstance⟩

noncomputable example (hf : IsFaithfulModuleCategory C M) :
    C ≌ DualModuleCategory (DualModuleCategory C M k) M k := by
  let := doubleDualIsEquivalenceOfFaithful k hf
  exact (doubleDualAction k C M).asEquivalence

#print axioms mem_essImage_of_isCokernel
#print axioms mem_essImage_of_covering_family
#print axioms preservesCokernels_of_evaluation
#print axioms doubleDualAction_preservesCokernel
#print axioms composite_preservesCokernel
#print axioms doubleDualEssSurjOfFaithfulOrbit
#print axioms doubleDualIsEquivalenceOfFaithful
