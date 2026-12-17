/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:23:30 +08:00
-/
import CatLib.HopfAlgebra.Takeuchi

open CategoryTheory CatLib Limits

universe u
variable (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [EssentiallySmall.{u} C] [LocallyFinite k C]

-- No projective or finite-simple-class hypotheses.
example (split : IsSplit k C) :
    ∃ F : C ⥤ ModuleCat.{u} k, F.Additive ∧ F.Linear k ∧ F.Faithful ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      (∀ X, FiniteDimensional k (F.obj X)) ∧
      ∀ X : C, [Simple X] → Module.finrank k (F.obj X) = 1 :=
  exists_simpleLine_functor k C split (LocallyFinite.finite_length (k := k))

example [IsAlgClosed k] :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : Coalgebra k A),
      IsPointedCoalgebra k A ∧ ∃ E : C ≌ FiniteRightComodule k A, E.functor.Linear k :=
  exists_pointedCoalgebra k C

#print axioms IsEssentialEpi.factors
#print axioms SimpleLine.finite
#print axioms SimpleLine.faithful
#print axioms RestrictedHom.simple_obj
#print axioms RestrictedHom.finrank_rep
#print axioms RestrictedHom.exists_functor
#print axioms RestrictedHom.simple_ind
#print axioms RestrictedHom.cover_op
#print axioms exists_simpleLine_functor
#print axioms exists_pointedCoalgebra_of_split
#print axioms exists_pointedCoalgebra
