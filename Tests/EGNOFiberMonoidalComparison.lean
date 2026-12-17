/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:28:59 +08:00
-/
import CatLib.TensorCategory.Reconstruction.MonoidalComparison

open CategoryTheory CatLib CatLib.FiberEnd

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

example (h : IsFiberFunctor k F) :
    letI := ofFiberFunctor k F h
    FiniteDimensional k (End F) ∧ FiberEquivalent k F (FiniteModuleRep.forget k (End F)) :=
  ⟨finite_of_fiberFunctor k F h, reconstruction k F h⟩

#check reconstruction
#print axioms comparisonUnitIso
#print axioms comparison_tensor_comm
#print axioms comparisonTensorIso
#print axioms comparisonMonoidal
#print axioms comparison_ε_hom
#print axioms comparison_μ_hom
#print axioms comparison_forget_monoidallyIsomorphic
#print axioms reconstruction
