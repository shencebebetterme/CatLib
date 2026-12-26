/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness

@[expose] public section
/-!
# Lemmas on exact pairings

A morphism into the second object of an exact pairing is determined by its composite with the
evaluation by the tensor–hom adjunction.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into the second object of an exact pairing is determined by its evaluation. -/
lemma whiskerRight_comp_evaluation_injective {X Y Z : C} [p : ExactPairing X Y] {g h : Z ⟶ Y}
    (w : g ▷ X ≫ ε_ X Y = h ▷ X ≫ ε_ X Y) : g = h := by
  let d := @HasRightDual.mk C _ _ X Y p
  apply (cancel_mono (λ_ Y).inv).mp
  exact (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) (Y := Z) g).symm.trans
    ((congrArg (tensorRightHomEquiv Z X Y (𝟙_ C)) w).trans
      (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) (Y := Z) h))

end CatLib.FusionCategory
