/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:35:31 +08:00
-/
import CatLib.TensorCategory.Module.Separated

open CategoryTheory Limits MonoidalCategory CatLib CatLib.ModuleDirectSum
open scoped CatLib.AbelianProduct CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts

#check sumFunctor
#check sumFunctor_isEquivalence
#check sumModuleFunctor
#check separatedEquivalence
#check exists_separatedEquivalence

#print axioms sumFunctor_faithful
#print axioms sumFunctor_full
#print axioms sumFunctor_linear
#print axioms sumFunctor_isEquivalence
#print axioms sumModuleFunctor
#print axioms separatedEquivalence
#print axioms exists_separatedEquivalence

section
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] {S T : ObjectProperty M} [S.IsSerreClass] [T.IsSerreClass]
    (k : Type*) [Field k] [Abelian C] [Linear k C] [Linear k M] [LinearModuleCategory C M k]
    (cS : IsModuleSubcategory C S) (cT : IsModuleSubcategory C T)
    (disj : ∀ X, S X → T X → IsZero X)
    (split : ∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B))

include k disj split in
example :
    letI := fullSubcategoryAction S cS
    letI := fullSubcategoryAction T cT
    Nonempty (ModuleEquivalence C (S.FullSubcategory × T.FullSubcategory) M) :=
  ⟨separatedEquivalence cS cT disj split⟩
end
