/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Pivotal.Trace.
-/
module
/-
Traces and partial traces with respect to two-sided duals.
-/
public import CatLib.TensorCategory.Pivotal.IteratedTrace

@[expose] public section
/-! # Traces and partial traces for two-sided duals -/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- Cyclicity of the right partial trace in the traced strand: a morphism `p : X ⟶ Y` whose
mates agree may be moved from the bottom of the `X` strand to the top. -/
theorem rightPartialTrace_cyclic {V W : C} (p : X ⟶ Y) (hp : MatesAgree X X' Y Y' p)
    (h : V ⊗ Y ⟶ W ⊗ X) :
    rightPartialTrace X X' (V ◁ p ≫ h) = rightPartialTrace Y Y' (h ≫ W ◁ p) := by
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (η_ X X' ≫ p ▷ X') ⊗≫ h ▷ X' ⊗≫ W ◁ ε_ X' X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ (V ⊗ Y) ◁ rightMate X X' Y Y' p ⊗≫ h ▷ X' ⊗≫
          W ◁ ε_ X' X ⊗≫ 𝟙 _ := by
      rw [← coevaluation_rightMate X X' Y Y' p]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ ((V ⊗ Y) ◁ rightMate X X' Y Y' p ≫ h ▷ X') ⊗≫
          W ◁ ε_ X' X ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ h ▷ Y' ⊗≫ W ◁ (X ◁ leftMate X X' Y Y' p ≫ ε_ X' X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hp]; monoidal
    _ = _ := by rw [leftMate_evaluation X X' Y Y' p]; monoidal

/-- Cyclicity of the left partial trace in the traced strand. -/
theorem leftPartialTrace_cyclic {V W : C} (p : X ⟶ Y) (hp : MatesAgree X X' Y Y' p)
    (h : Y ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (p ▷ V ≫ h) = leftPartialTrace Y Y' (h ≫ p ▷ W) := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X ≫ X' ◁ p) ▷ V ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ V ⊗≫ leftMate X X' Y Y' p ▷ (Y ⊗ V) ⊗≫ X' ◁ h ⊗≫
          ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      rw [← coevaluation_leftMate X X' Y Y' p]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ V ⊗≫ (leftMate X X' Y Y' p ▷ (Y ⊗ V) ≫ X' ◁ h) ⊗≫
          ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ V ⊗≫ Y' ◁ h ⊗≫ (rightMate X X' Y Y' p ▷ X ≫ ε_ X X') ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← hp]; monoidal
    _ = _ := by rw [rightMate_evaluation X X' Y Y' p]; monoidal

/-- Cyclicity of the left trace: `tr (f ≫ g) = tr (g ≫ f)` when the mates of `f` agree. -/
theorem leftTrace_cyclic (f : X ⟶ Y) (hf : MatesAgree X X' Y Y' f) (g : Y ⟶ X) :
    leftTrace X X' (f ≫ g) = leftTrace Y Y' (g ≫ f) := by
  dsimp only [leftTrace]
  calc
    _ = (η_ X' X ≫ X' ◁ f) ≫ X' ◁ g ≫ ε_ X X' := by simp
    _ = η_ Y' Y ≫ (leftMate X X' Y Y' f ▷ Y ≫ X' ◁ g) ≫ ε_ X X' := by
      rw [← coevaluation_leftMate X X' Y Y' f]; simp
    _ = η_ Y' Y ≫ Y' ◁ g ≫ (rightMate X X' Y Y' f ▷ X ≫ ε_ X X') := by
      rw [← whisker_exchange, ← hf]; simp
    _ = _ := by rw [rightMate_evaluation X X' Y Y' f]; simp

/-- The left trace of the left mate of an endomorphism, on the dual object, is the right trace
of the endomorphism. -/
theorem leftTrace_leftMate (f : X ⟶ X) :
    leftTrace X' X (leftMate X X' X X' f) = rightTrace X X' f := by
  dsimp only [rightTrace, leftTrace]
  rw [leftMate_evaluation X X' X X' f]

end

section

variable (X X' X'' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing X X'']
  [ExactPairing X'' X]

/-- The left trace does not depend on the two-sided dual, in the same sense. -/
theorem leftTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) (f : X ⟶ X) :
    leftTrace X X' f = leftTrace X X'' f := by
  simpa using leftTrace_cyclic X X' X X'' (𝟙 X) h f

/-- The right partial trace does not depend on the two-sided dual, in the same sense. -/
theorem rightPartialTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) {V W : C}
    (g : V ⊗ X ⟶ W ⊗ X) : rightPartialTrace X X' g = rightPartialTrace X X'' g := by
  simpa using rightPartialTrace_cyclic X X' X X'' (𝟙 X) h g

/-- The left partial trace does not depend on the two-sided dual, in the same sense. -/
theorem leftPartialTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) {V W : C}
    (g : X ⊗ V ⟶ X ⊗ W) : leftPartialTrace X X' g = leftPartialTrace X X'' g := by
  simpa using leftPartialTrace_cyclic X X' X X'' (𝟙 X) h g

end

end Pivotal
