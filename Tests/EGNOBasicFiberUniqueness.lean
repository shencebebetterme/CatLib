/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:35:02 +08:00
-/
import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness

open CategoryTheory CategoryTheory.Limits CatLib CatLib.FiniteAbelianCategory

universe u v
variable (k : Type v) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{v} k) [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ X, FiniteDimensional k (F.obj X)]

-- As in EGNO 1.9.15, every exact functor with simple fibers of rank one
-- is isomorphic to the functor built from the projective covers.
example (hs : IsSplit k C) (h : ∀ (X : C) [Simple X], Module.finrank k (F.obj X) = 1) :
    Nonempty (F ≅ basicFiber k C) := by
  apply nonempty_iso_of_finrank_simple k
  intro X hX
  rw [h, finrank_basicFiber_obj_simple k hs]

#check projective_iso_of_finrank_hom_simple
#check nonempty_iso_of_finrank_simple
#print axioms projective_iso_of_finrank_hom_simple
#print axioms vectorFunctor_represented_by_projective
#print axioms nonempty_iso_of_finrank_simple
