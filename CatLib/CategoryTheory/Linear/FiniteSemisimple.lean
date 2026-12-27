/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Util.TermReduce
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import CatLib.CategoryTheory.Semisimple.SimpleClasses
/-
Finite semisimple linear categories.
-/
public import CatLib.CategoryTheory.Linear.Semisimple
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section
/-!
# Finite semisimple categories

A linear category over a field whose spaces of morphisms are finite-dimensional is finite
semisimple when it is semisimple, in the sense of `CategoryTheory.IsSemisimpleCategory`, and has
only finitely many simple objects up to isomorphism.  The finite-dimensional vector spaces over
a field are the basic example, with one simple object up to isomorphism.

## Main definitions

* `CategoryTheory.Linear.IsFiniteSemisimple`: a linear category over a field with
  finite-dimensional spaces of morphisms that is semisimple with finitely many isomorphism
  classes of simple objects.
-/

namespace CategoryTheory

universe w v u

open CatLib

/-- Finite semisimplicity consists of Schur decompositions, finite biproducts,
split idempotents, finite-dimensional Hom spaces and a finite simple skeleton.
See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §1.1. -/
class Linear.IsFiniteSemisimple (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] : Prop extends IsSemisimpleCategory C where
  /-- Every morphism space is finite-dimensional. -/
  finiteDimensional_hom : ∀ X Y : C, Module.Finite k (X ⟶ Y)
  /-- The skeleton of the simple objects is finite. -/
  finite_simpleClasses : Finite (SimpleClass C)

namespace Linear.IsFiniteSemisimple
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The covering-family formulation of finite semisimplicity. -/
theorem of_finset (h : IsSemisimpleCategory C) (hf : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (s : Finset C) (hs : ∀ X : C, Simple X → ∃ Y ∈ s, Nonempty (X ≅ Y)) :
    IsFiniteSemisimple k C :=
  { toIsSemisimpleCategory := h, finiteDimensional_hom := hf,
    finite_simpleClasses := SimpleClass.finite_of_finset hs }

include k in
/-- Read off a finite family of representatives from the simple skeleton. -/
theorem exists_finset (h : IsFiniteSemisimple k C) :
    ∃ s : Finset C, ∀ X : C, Simple X → ∃ Y ∈ s, Nonempty (X ≅ Y) := by
  have := h.finite_simpleClasses
  exact SimpleClass.exists_finset C

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite abelian category with finite simple decompositions is finite semisimple. -/
theorem of_finiteAbelian (k : Type*) [Field k] (A : Type*) [Category* A] [Abelian A]
    [Linear k A] [FiniteAbelianCategory k A] (h : ∀ X : A, CatLib.IsFiniteSemisimple X) :
    IsFiniteSemisimple k A where
  toHasSchurDecomposition := HasSchurDecomposition.ofAbelian h
  toHasFiniteBiproducts := inferInstance
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom := LocallyFinite.hom_finite (k := k)
  finite_simpleClasses := FiniteAbelianCategory.finite_simples (k := k)

/-- The same result for a compatible abelian structure on the given additive category. -/
theorem of_admits (k : Type*) [Field k] (A : Type*) [Category* A] [Preadditive A]
    [Linear k A] [AdmitsFiniteAbelian k A] [HasSimpleBiproducts A] :
    IsFiniteSemisimple k A := by
  let := abelianOfPreadditive _ (AdmitsFiniteAbelian.abelian (k := k) (C := A))
  have := AdmitsFiniteAbelian.laws (k := k) (C := A)
  exact of_finiteAbelian k A fun X => (hasSimpleBiproduct_iff X).mp
    (HasSimpleBiproducts.decompose X)

end Linear.IsFiniteSemisimple

end CategoryTheory
