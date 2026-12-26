/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.NilpotentSubcategory
public import Canon.Lemmas.TensorCat.Unitary.NormSq
public import Mathlib.Data.Int.Order.Units

@[expose] public section
/-! # Positive daggers and the positive re-signing of a proper monoidal dagger -/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory Limits FurtherNotions

/-- The dagger of a `ℂ`-linear category is positive when, for every non-zero morphism
`f : X ⟶ Y` such that `f ≫ f†` is a scalar multiple `c • 𝟙 X` of the identity, the scalar `c`
is a positive real number.  In a fusion category this says that the Hermitian forms on the
morphisms out of simple objects are positive definite. -/
def IsPositiveDagger (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (c : ℂ), f ≠ 0 → f ≫ dagger f = c • 𝟙 X → ∃ r : ℝ, 0 < r ∧ c = r

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- In a fusion category with a positive dagger, the squared norm of a non-zero morphism out of
a simple object is positive. -/
theorem IsPositiveDagger.daggerNormSq_pos [DaggerCategory C] (h : IsPositiveDagger C) {S Y : C}
    [Simple S] {g : S ⟶ Y} (hg : g ≠ 0) : 0 < daggerNormSq g := by
  obtain ⟨r, hr, e⟩ := h g _ hg (comp_dagger_self_eq_daggerNormSq_smul g)
  rw [Complex.ofReal_injective e]
  exact hr

end TensorCat
