/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Dagger.AdmitsNorm
public import CatLib.FusionCategory.Unitarity.Linear
public import CatLib.CategoryTheory.Linear.EndScalar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Seminorm
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
open CatLib
/-! # C*-tensor categories and positive monoidal auto-equivalences -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory DaggerCategory Filter Topology

section Category

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerLinear C]

/-- **Semisimplicity** of a C*-category: finite biproducts exist, and each object splits into
finitely many summands `S` that satisfy `End S = ℂ`, the simple objects. Infinitely many classes
of simple objects are allowed.

See more: reutter-uniqueness-unitary-structure p.6
Convention: a simple object is one whose endomorphisms are exactly the scalar multiples of its identity and form a line, as in the source; a direct sum is a biproduct, which in a C*-category can then be chosen orthogonal. -/
class IsSemisimpleCStarCategory : Prop extends AdmitsCStarNorm C where
  hasFiniteBiproducts : HasFiniteBiproducts C
  exists_simples_biproduct (X : C) : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt)

end Category

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] [DaggerLinear D]

end CatLib.TensorCategory
