/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.PivotalCyclic.
-/
module
/-
Cyclicity and linearity of the left trace of a pivotal category.
-/
public import Canon.Lemmas.TensorCat.PivotalCyclic

@[expose] public section
/-! # The left trace of a pivotal category is cyclic and linear -/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The right trace is additive. -/
theorem rightTrace_add {X : C} (f g : X ⟶ X) :
    rightTrace (f + g) = rightTrace f + rightTrace g := by
  simp [rightTrace]

/-- The right trace of the zero morphism is zero. -/
theorem rightTrace_zero (X : C) : rightTrace (0 : X ⟶ X) = 0 := by
  simp [rightTrace]

/-- The right trace is linear. -/
theorem rightTrace_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] {X : C}
    (a : k) (f : X ⟶ X) : rightTrace (a • f) = a • rightTrace f := by
  simp [rightTrace]

end Preadditive

end PivotalCategoryB

end CategoryTheory
