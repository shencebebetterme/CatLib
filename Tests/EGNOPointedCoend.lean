/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:27:46 +08:00
-/
import CatLib.HopfAlgebra.PointedCoend

open CategoryTheory Limits CatLib CatLib.MatrixCoefficient

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    [∀ X, FiniteDimensional k (F.obj X)] [Abelian C] [Linear k C] [F.Additive]
    [F.Linear k] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [EssentiallySmall.{u} C]

example (h : ∀ (X : C) [Simple X], Module.finrank k (F.obj X) = 1) :
    letI := MatrixCoefficient.hasCoend F
    IsPointedCoalgebra k (MatrixCoefficient.Coend F) :=
  isPointedCoalgebra_of_finrank_simple F h

#print axioms RightCoaction.simple_toFiniteRightComodule
#print axioms RightCoaction.finrank_toFiniteRightComodule
#print axioms finrank_comparison
#print axioms isPointedCoalgebra_of_finrank_simple
