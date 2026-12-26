/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.TensorCat.CStarPositive
public import Canon.TensorCat.Scalar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Seminorm
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # C*-tensor categories and positive monoidal auto-equivalences -/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory DaggerCategory Filter Topology

section Category

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A dagger category over `ℂ` is a **C*-category** when every `f† ∘ f` is of the form `g† ∘ g`
for an endomorphism `g` of the source of `f`, and the spaces of morphisms carry norms for which
they are complete, with `‖g ∘ f‖ ≤ ‖g‖ ‖f‖` and `‖f† ∘ f‖ = ‖f‖²`. Such norms are unique, so
that this is a property of the dagger and no further data.

See more: reutter-uniqueness-unitary-structure p.6
Convention: the norm is not written as a formula but asked to exist, as Banach norms with the C*-identity; it is then the square root of the spectral radius of `f† ∘ f`, which is the source's formula with the square root that is missing there. -/
class IsCStarCategory : Prop where
  cstarPositive : IsCStarPositive C
  exists_cstarNorm : ∃ N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y),
    (∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
      (∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
        (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
          ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0)) ∧
      (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
      ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2

/-- **Semisimplicity** of a C*-category: finite biproducts exist, and each object splits into
finitely many summands `S` that satisfy `End S = ℂ`, the simple objects. Infinitely many classes
of simple objects are allowed.

See more: reutter-uniqueness-unitary-structure p.6
Convention: a simple object is one whose endomorphisms are exactly the scalar multiples of its identity and form a line, as in the source; a direct sum is a biproduct, which in a C*-category can then be chosen orthogonal. -/
class IsSemisimpleCStarCategory : Prop extends IsCStarCategory C where
  hasFiniteBiproducts : HasFiniteBiproducts C
  exists_simples_biproduct (X : C) : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧ Nonempty b.IsBilimit ∧
      Nonempty (X ≅ b.pt)

end Category

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]

end TensorCat
