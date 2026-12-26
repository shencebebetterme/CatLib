/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The coevaluation of the twisted swapped pairing in the form of a ribbon category, the removal
of a kink, and a left closure as a right partial trace.
-/
public import CatLib.TensorCategory.Pivotal.Ribbon

@[expose] public section
/-! # The twisted swapped pairing: coevaluation and kinks -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A kink is removed: closing the second strand of the braiding of `X` with itself by the
coevaluation and the swapped evaluation gives the identity of `X`. -/
theorem kink_eq_id (X X' : C) [ExactPairing X X'] :
    (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
      X ◁ swapEvaluation X X' ≫ (ρ_ X).hom = 𝟙 X := by
  have hex : (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ (β_ X X').hom =
      (β_ X (X ⊗ X')).hom ≫ (α_ X X' X).hom := by
    rw [braiding_tensor_right_hom]; simp
  calc
    _ = (ρ_ X).inv ≫ X ◁ η_ X X' ≫ ((α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
          X ◁ (β_ X X').hom) ≫ X ◁ ε_ X X' ≫ (ρ_ X).hom := by
      simp [swapEvaluation]
    _ = (ρ_ X).inv ≫ (X ◁ η_ X X' ≫ (β_ X (X ⊗ X')).hom) ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X' ≫
          (ρ_ X).hom := by
      rw [hex]; simp
    _ = (ρ_ X).inv ≫ (β_ X (𝟙_ C)).hom ≫ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ≫
          (ρ_ X).hom := by
      rw [braiding_naturality_right]; simp
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]; simp

/-- The right partial trace of the braiding of `X` with itself, for the pairing twisted by an
automorphism `t` of `X`, is `t`. -/
theorem rightPartialTrace_braiding (X X' : C) [ExactPairing X X'] (t : X ≅ X) :
    @rightPartialTrace C _ _ X X' _ (twistedSwap X X' t) X X (β_ X X).hom = t.hom := by
  let _ := twistedSwap X X' t
  dsimp only [rightPartialTrace]
  rw [twistedSwap_evaluation]
  have hnat : (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ t.hom ▷ X' =
      t.hom ▷ X ▷ X' ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ← braiding_naturality_left,
      comp_whiskerRight_assoc]
  calc
    _ = (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ ((β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
          X ◁ t.hom ▷ X') ≫ X ◁ swapEvaluation X X' ≫ (ρ_ X).hom := by
      simp
    _ = t.hom ≫ ((ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫
          (α_ X X X').hom ≫ X ◁ swapEvaluation X X' ≫ (ρ_ X).hom) := by
      rw [hnat]
      simp only [Category.assoc]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc]
    _ = _ := by
      rw [kink_eq_id, Category.comp_id]

end Pivotal

namespace ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable [RightRigidCategory C]

end ModifiedTrace
