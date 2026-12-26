/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.Unitary
public import Canon.TensorCat.CStarPositive
public import Canon.TensorCat.Functor
public import Canon.TensorCat.Scalar
public import Canon.TensorCat.Simples
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
/-! # C*-categories: the definitions of the unitary toolkit -/

universe v u v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Star

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- The two positivity laws of a dagger, as for C*-categories: `f† ≫ f = 0` only for `f = 0`,
and every `f ≫ f†` is `g ≫ g†` for an endomorphism `g`. -/
class IsCStarCat (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [DaggerCategory D] : Prop where
  eq_zero_of_dagger_comp_self {X Y : D} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0
  cstarPositive : IsCStarPositive D

/-- The scalar of `u ≫ v†`, for two morphisms `u`, `v` from an object `S` to an object `Y`. When
`S` is simple this is the Hermitian form on the morphisms from `S` to `Y`: linear in `u` and
conjugate-linear in `v`. -/
noncomputable def daggerInner {S Y : D} (u v : S ⟶ Y) : ℂ :=
  endScalar ℂ (u ≫ dagger v)

/-- An isometric decomposition of an object `Y`: a finite family of morphisms `v a` from chosen
simple objects to `Y` which are isometries, `v a ≫ (v a)† = 𝟙`, have orthogonal ranges,
`v a ≫ (v b)† = 0` for `a ≠ b`, and add up to the identity, `∑ a, (v a)† ≫ v a = 𝟙 Y`. -/
structure IsometricDecomposition (Y : D) where
  /-- The index set of the summands. -/
  J : Type
  /-- The index set is finite. -/
  fintype : Fintype J
  /-- The index set has decidable equality. -/
  decEq : DecidableEq J
  /-- The class of the simple object of a summand. -/
  cls : J → SimpleClass D
  /-- The isometry from the chosen simple object of a summand. -/
  v : ∀ a, (cls a).out ⟶ Y
  comp_dagger_self : ∀ a, v a ≫ dagger (v a) = 𝟙 (cls a).out
  comp_dagger_of_ne : ∀ a b, a ≠ b → v a ≫ dagger (v b) = 0
  sum_dagger_comp : ∑ a, dagger (v a) ≫ v a = 𝟙 Y

/-- The index set of an isometric decomposition is finite. -/
instance IsometricDecomposition.instFintypeJ {Y : D} (d : IsometricDecomposition Y) :
    Fintype d.J :=
  d.fintype

/-- The index set of an isometric decomposition has decidable equality. -/
instance IsometricDecomposition.instDecidableEqJ {Y : D} (d : IsometricDecomposition Y) :
    DecidableEq d.J :=
  d.decEq

end Star

end TensorCat
