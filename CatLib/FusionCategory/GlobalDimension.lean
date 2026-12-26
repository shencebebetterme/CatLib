/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite semisimple categories and the number of their simple objects.
-/
public import CatLib.CategoryTheory.Linear.Semisimple
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Util.TermReduce

@[expose] public section
/-! # Finite semisimple categories -/

universe w v u

namespace CategoryTheory

/-- A category `C` that is linear over a field `k` is *finite semisimple* when it is a
semisimple category (additive, every object a direct sum of finitely many simple objects,
composites of nonzero morphisms between simple objects nonzero, idempotents split), each space
of morphisms of `C` is finite-dimensional over `k`, and the simple objects of `C` fall into
finitely many isomorphism classes. For instance `IsFiniteSemisimpleCategory (FGModuleCat ℚ) ℚ`
holds, with one class of simple objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
See more: douglas-reutter-fusion-2-categories-4-manifolds p.11
See more: douglas-reutter-fusion-2-categories-4-manifolds p.12
Convention: the finite-dimensionality of the spaces of morphisms, which the source builds into the words "linear category", is the clause `finiteDimensional_hom`; the field `k` is the explicit argument after `C`, and where it is left out it is the field of the last hypothesis `Field k` of the local context. -/
class IsFiniteSemisimpleCategory (C : Type u) [Category.{v} C] [Preadditive C]
    (k : Type w := by exact beta% (fun (k : Type _) (_ : Field k) => k) _ ‹Field _›)
    [Field k] [Linear k C] : Prop extends IsSemisimpleCategory C where
  /-- Each space of morphisms is finite-dimensional over the field. -/
  finiteDimensional_hom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)
  /-- The isomorphism classes of simple objects are finite in number. -/
  finite_simpleClasses : Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out}

end CategoryTheory
