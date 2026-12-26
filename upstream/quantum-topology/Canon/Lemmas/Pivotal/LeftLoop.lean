/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Loops on the left, and loops around tensor products of strands.
-/
public import Canon.Lemmas.Pivotal.Braided

@[expose] public section
/-! # Loops on the left and loops around tensor products -/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (X X' Y Y' Z Z' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y] [ExactPairing Z Z'] [ExactPairing Z' Z]

/-- A loop around a strand `V` that has trivial double braiding with its colour `X` is the
right dimension of `X`, acting on `V` as an endomorphism of the unit object. -/
theorem encircle_of_monodromy_eq_id {V : C} (h : monodromy V X = 𝟙 (V ⊗ X)) :
    encircle X X' V = (ρ_ V).inv ≫ V ◁ rightTrace X X' (𝟙 X) ≫ (ρ_ V).hom := by
  have h' := rightPartialTrace_tensorHom X X' (𝟙 V) (𝟙 X)
  rw [Category.id_comp] at h'
  rw [← h']
  simp [encircle, h]

end Pivotal
