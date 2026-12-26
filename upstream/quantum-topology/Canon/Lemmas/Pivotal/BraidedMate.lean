/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Mates of braidings: with respect to the tensor pairings, the mate of the braiding of two
objects is the braiding of their duals.
-/
public import Canon.Lemmas.Center.Mate
public import Canon.Lemmas.Pivotal.Twist

@[expose] public section
/-! # Mates of braidings -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into a right dual object is determined by its pairing with the evaluation. -/
theorem eq_of_whiskerRight_comp_evaluation_eq {X X' W : C} [ExactPairing X X'] {g g' : W ⟶ X'}
    (h : g ▷ X ≫ ε_ X X' = g' ▷ X ≫ ε_ X X') : g = g' := by
  have key : ∀ g : W ⟶ X', g = (ρ_ W).inv ≫ W ◁ η_ X X' ≫ (α_ W X X').inv ≫
      (g ▷ X ≫ ε_ X X') ▷ X' ≫ (λ_ X').hom := by
    intro g
    symm
    calc
      _ = 𝟙 _ ⊗≫ (W ◁ η_ X X' ≫ g ▷ (X ⊗ X')) ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = g := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [key g, key g', h]

/-- The mate with respect to another dual: if `t'` is the mate of `t` with respect to the dual
`X'`, and `t''` corresponds to `t'` under the comparison morphism `X'' ⟶ X'` of the duals, then
`t''` is the mate of `t` with respect to the dual `X''`. -/
theorem rightMate_eq_of_comm (X X' X'' : C) [ExactPairing X X'] [ExactPairing X X'']
    (t : X ⟶ X) (t' : X' ⟶ X') (t'' : X'' ⟶ X'') (h : rightMate X X' X X' t = t')
    (hn : t'' ≫ rightMate X X' X X'' (𝟙 X) = rightMate X X' X X'' (𝟙 X) ≫ t') :
    rightMate X X'' X X'' t = t'' := by
  have h2 := rightMate_evaluation X X' X X'' (𝟙 X)
  rw [whiskerLeft_id, Category.id_comp] at h2
  apply eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := X'')
  rw [rightMate_evaluation X X'' X X'' t]
  symm
  calc
    _ = (t'' ≫ rightMate X X' X X'' (𝟙 X)) ▷ X ≫ ε_ X X' := by
      rw [← h2, comp_whiskerRight, Category.assoc]
    _ = rightMate X X' X X'' (𝟙 X) ▷ X ≫ (rightMate X X' X X' t ▷ X ≫ ε_ X X') := by
      rw [hn, ← h, comp_whiskerRight, Category.assoc]
    _ = (rightMate X X' X X'' (𝟙 X) ▷ X ≫ X' ◁ t) ≫ ε_ X X' := by
      rw [rightMate_evaluation X X' X X' t, Category.assoc]
    _ = _ := by
      rw [← whisker_exchange, Category.assoc, h2]

variable [BraidedCategory C]

/-- The closure of an endomorphism `g` of `X` by the coevaluation and the swapped evaluation
does not depend on the right dual of `X`. -/
theorem coevaluation_comp_swapEvaluation_eq (X X' X'' : C) [ExactPairing X X']
    [ExactPairing X X''] (g : X ⟶ X) :
    η_ X X' ≫ g ▷ X' ≫ swapEvaluation X X' = η_ X X'' ≫ g ▷ X'' ≫ swapEvaluation X X'' := by
  have h1 := coevaluation_rightMate X X' X X'' (𝟙 X)
  have h2 := rightMate_evaluation X X' X X'' (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at h1
  rw [whiskerLeft_id, Category.id_comp] at h2
  symm
  dsimp only [swapEvaluation]
  calc
    _ = η_ X X'' ≫ g ▷ X'' ≫ ((β_ X X'').hom ≫ rightMate X X' X X'' (𝟙 X) ▷ X) ≫ ε_ X X' := by
      rw [← h2]; simp only [Category.assoc]
    _ = η_ X X'' ≫ (g ▷ X'' ≫ X ◁ rightMate X X' X X'' (𝟙 X)) ≫ (β_ X X').hom ≫ ε_ X X' := by
      rw [← braiding_naturality_right]; simp only [Category.assoc]
    _ = (η_ X X'' ≫ X ◁ rightMate X X' X X'' (𝟙 X)) ≫ g ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
      rw [← whisker_exchange]; simp only [Category.assoc]
    _ = _ := by rw [h1]

/-- The mate of an endomorphism `g` of `X` is an endomorphism of the dual `X'`, and `X` is a
dual of `X'` by the swapped pairing. The closure of the mate by that pairing and its swapped
evaluation is the closure of `g`. -/
theorem coevaluation_comp_rightMate_comp_swapEvaluation (X X' : C) [ExactPairing X X']
    (g : X ⟶ X) :
    (η_ X X' ≫ (β_ X' X).inv) ≫ rightMate X X' X X' g ▷ X ≫ (β_ X' X).hom ≫
        swapEvaluation X X' = η_ X X' ≫ g ▷ X' ≫ swapEvaluation X X' := by
  calc
    _ = η_ X X' ≫ ((β_ X' X).inv ≫ rightMate X X' X X' g ▷ X) ≫ (β_ X' X).hom ≫
          swapEvaluation X X' := by
      simp only [Category.assoc]
    _ = (η_ X X' ≫ X ◁ rightMate X X' X X' g) ≫ ((β_ X' X).inv ≫ (β_ X' X).hom) ≫
          swapEvaluation X X' := by
      rw [← braiding_inv_naturality_right]; simp only [Category.assoc]
    _ = _ := by
      rw [coevaluation_rightMate X X' X X' g, Iso.inv_hom_id, Category.id_comp, Category.assoc]

end Pivotal
