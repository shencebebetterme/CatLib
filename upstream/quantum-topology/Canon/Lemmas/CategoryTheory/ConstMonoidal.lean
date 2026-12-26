/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal structures on constant functors.
-/
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section
/-! # Constant functors between monoidal categories -/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The constant functor at a monoid object `A` is lax monoidal: the unit comparison is the
unit of `A` and every tensor comparison is the multiplication of `A`. -/
@[reducible]
def constLaxMonoidal (A : D) [MonObj A] : ((Functor.const C).obj A).LaxMonoidal where
  ε := (MonObj.one : 𝟙_ D ⟶ A)
  μ _ _ := (MonObj.mul : A ⊗ A ⟶ A)
  μ_natural_left _ _ := by simp
  μ_natural_right _ _ := by simp
  associativity _ _ _ := by simp
  left_unitality _ := by simp
  right_unitality _ := by simp

/-- The constant functor at the unit object is monoidal: the unit comparison is the identity
and every tensor comparison is the unitor `𝟙_ D ⊗ 𝟙_ D ≅ 𝟙_ D`. -/
@[reducible]
def constUnitMonoidalB : ((Functor.const C).obj (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      μIso_hom_natural_left := (constLaxMonoidal C (𝟙_ D)).μ_natural_left
      μIso_hom_natural_right := (constLaxMonoidal C (𝟙_ D)).μ_natural_right
      associativity := (constLaxMonoidal C (𝟙_ D)).associativity
      left_unitality := (constLaxMonoidal C (𝟙_ D)).left_unitality
      right_unitality := (constLaxMonoidal C (𝟙_ D)).right_unitality }

end CategoryTheory.Functor
