/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:17:52 +08:00
-/
import CatLib.FusionCategory.Finiteness.FiberFunctors

/-! # Fiber functors with values in the ambient category of modules -/

open CategoryTheory CatLib

universe w
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C]
    {ι : Type*} (T : ι → C ⥤ ModuleCat.{w} k) [∀ i, (T i).Monoidal]

example (h : ∀ i, IsFiberFunctor k (T i)) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ e : T i ≅ T j, e.hom.IsMonoidal :=
  finite_fiberFunctors k T h

example (h : ∀ i, IsFiberFunctor k (T i))
    (hinj : ∀ i j, (e : T i ≅ T j) → e.hom.IsMonoidal → i = j) : Finite ι :=
  finite_of_pairwise_fiberFunctors k T h hinj

#print axioms CatLib.finite_vectorSpaceTensorFunctors
#print axioms CatLib.finite_fiberFunctors
#print axioms CatLib.finite_of_pairwise_fiberFunctors
