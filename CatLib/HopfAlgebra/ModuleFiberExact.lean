/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:33:08 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteTakeuchi
public import CatLib.CategoryTheory.FGModuleSimple
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! # The underlying vector space of a finite module

The forgetful functor preserves finite limits and finite colimits by the
corresponding results for finitely generated modules and restriction of
scalars. Over an algebraically closed field a basic algebra has
one-dimensional simple fibers, by Schur's lemma.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
open scoped ModuleCat

universe u
variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- Forgetting the module structure preserves addition of morphisms. -/
instance moduleFiber_additive : (moduleFiber k A).Additive where
  map_add := rfl

/-- The fiber functor is faithful and exact. No finite dimension is
needed for the algebra as long as it is left Noetherian. -/
theorem moduleFiber_faithful_exact [IsNoetherianRing A] :
    (moduleFiber k A).Faithful ∧ PreservesFiniteLimits (moduleFiber k A) ∧
      PreservesFiniteColimits (moduleFiber k A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable [FiniteDimensional k A]

/-- Finite generation over a finite-dimensional algebra gives finite-dimensional fibers. -/
instance moduleFiber_obj_finite (X : FGModuleCat.{u} A) :
    FiniteDimensional k ((moduleFiber k A).obj X) := by
  change FiniteDimensional k X.obj
  exact Module.Finite.trans A X.obj

/-- For a basic algebra, the fiber of every simple module is a line. -/
theorem finrank_moduleFiber_obj_simple [IsAlgClosed k]
    (h : IsMulCommutative (A ⧸ Ring.jacobson A)) (X : FGModuleCat.{u} A) [Simple X] :
    Module.finrank k ((moduleFiber k A).obj X) = 1 := by
  have : IsSimpleModule A X.obj := (FGModuleCat.simple_iff_isSimpleModule X).mp inferInstance
  have : FiniteDimensional k X.obj := moduleFiber_obj_finite k A X
  exact finrank_simple_of_commutative_mod_jacobson k X.obj
    ((commutative_jacobson_quotient_iff A).mp h)

end CatLib
