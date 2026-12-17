/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:26:19 +08:00
-/
import CatLib.TensorCategory.Reconstruction.ComparisonEquivalence

open CategoryTheory Limits CatLib CatLib.FiberEnd

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] (F : C ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

example [F.Faithful] : (comparison k F).Full := comparison_full k F

example [PreservesFiniteColimits F] : (comparison k F).EssSurj := comparison_essSurj k F

example [F.Faithful] [PreservesFiniteColimits F] :
    ∃ E : C ≌ FiniteModuleRep k (End F), E.functor.Linear k ∧
      E.functor ⋙ FiniteModuleRep.forget k (End F) = F := by
  let := comparison_isEquivalence k F
  exact ⟨(comparison k F).asEquivalence, comparison_linear k F, comparison_forget k F⟩

#check comparison_isEquivalence
#print axioms exists_intertwiner_of_bijective_evaluation
#print axioms lift_intertwiner_of_represented
#print axioms comparisonDesc
#print axioms exists_comparison_cover
#print axioms FiniteModuleRep.subrepresentation
#print axioms FiniteModuleRep.kernelInclusion
#print axioms exists_comparison_relations
#print axioms comparison_essSurj
#print axioms comparison_full
#print axioms comparison_isEquivalence
