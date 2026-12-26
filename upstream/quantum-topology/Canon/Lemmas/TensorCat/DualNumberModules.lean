/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Modules over the dual numbers: a module that is not projective, the action of vector spaces
on them, and the failure of exactness of their tensor product.
-/
public import Canon.Lemmas.TensorCat.SemisimpleDirectSum
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Logic.Small.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section
/-! # Finitely generated modules over the dual numbers -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open scoped TensorProduct ChangeOfRings

universe v₁ u₁ v₂ u₂ u

section Exact

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- An additive functor between abelian categories sends short exact sequences to short exact
sequences when every object of the source is projective: every short exact sequence of the
source splits. -/
theorem map_shortExact_of_forall_projective (h : ∀ X : C, Projective X) (S : ShortComplex C)
    (hS : S.ShortExact) : (S.map F).ShortExact := by
  have := h S.X₃
  exact (hS.splittingOfProjective.map F).shortExact

/-- An additive functor out of an abelian category all of whose objects are projective
preserves finite limits. -/
theorem preservesFiniteLimits_of_forall_projective (h : ∀ X : C, Projective X) :
    PreservesFiniteLimits F := by
  have h03 := (Functor.exact_tfae F).out 1 4
  exact (h03.1 (map_shortExact_of_forall_projective F h)).1

/-- An additive functor out of an abelian category all of whose objects are projective
preserves finite colimits. -/
theorem preservesFiniteColimits_of_forall_projective (h : ∀ X : C, Projective X) :
    PreservesFiniteColimits F := by
  have h03 := (Functor.exact_tfae F).out 1 4
  exact (h03.1 (map_shortExact_of_forall_projective F h)).2

end Exact

end TensorCat
