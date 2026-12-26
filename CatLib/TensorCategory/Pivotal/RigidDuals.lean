/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.IteratedTrace.Properties
public import CatLib.TensorCategory.ExactPairing.Laws

@[expose] public section
/-! # Two-sided duals in a right rigid category -/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

namespace RigidDuals

section TwoSided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comparison isomorphism between two right duals of one object turns the evaluation of
the second pairing into that of the first. -/
theorem rightDualIso_hom_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Y₂ p₂ =
      @ExactPairing.evaluation _ _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simpa [rightDualIso] using this

/-- A morphism into a right dual `B'` of `B` is determined by its composite with the
evaluation `B' ⊗ B ⟶ 𝟙`. -/
theorem eq_of_whiskerRight_comp_evaluation_eq {A B B' : C} [ExactPairing B B'] {g g' : A ⟶ B'}
    (h : g ▷ B ≫ ε_ B B' = g' ▷ B ≫ ε_ B B') : g = g' := by
  have key : ∀ t : A ⟶ B', t = 𝟙 _ ⊗≫ A ◁ η_ B B' ⊗≫ (t ▷ B ≫ ε_ B B') ▷ B' ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η_ B B' ≫ t ▷ (B ⊗ B')) ⊗≫ ε_ B B' ▷ B' ⊗≫ 𝟙 _ := by monoidal
      _ = t ⊗≫ (B' ◁ η_ B B' ⊗≫ ε_ B B' ▷ B') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = t := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key g, key g', h]

/-- A morphism into a left dual `B'` of `B` is determined by its composite with the
evaluation `B ⊗ B' ⟶ 𝟙`. -/
theorem eq_of_whiskerLeft_comp_evaluation_eq {A B B' : C} [ExactPairing B' B] {g g' : A ⟶ B'}
    (h : B ◁ g ≫ ε_ B' B = B ◁ g' ≫ ε_ B' B) : g = g' := by
  have key : ∀ t : A ⟶ B', t = 𝟙 _ ⊗≫ η_ B' B ▷ A ⊗≫ B' ◁ (B ◁ t ≫ ε_ B' B) ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ B' B ▷ A ≫ (B' ⊗ B) ◁ t) ⊗≫ B' ◁ ε_ B' B ⊗≫ 𝟙 _ := by monoidal
      _ = t ⊗≫ (η_ B' B ▷ B' ⊗≫ B' ◁ ε_ B' B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = t := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key g, key g', h]

end TwoSided

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

end Loop

end RigidDuals

end Pivotal
