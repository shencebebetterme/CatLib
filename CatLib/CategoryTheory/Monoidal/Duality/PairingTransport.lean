/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:01:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness

/-! # Transporting the two ends of a dual pair

An isomorphism on either end extends uniquely to a pair of isomorphisms
preserving `η : 𝟙 ⟶ X ⊗ Y`. The resulting pair also preserves the cap.
This works for arbitrary specified dual pairs, without a rigid structure
on the whole category.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y X' Y' : C}
  (p : ExactPairing X Y) (q : ExactPairing X' Y')

/-- Transporting `X` by `i` determines `j` on its right dual. -/
theorem exists_pairing_right (i : X ≅ X') :
    ∃ j : Y ≅ Y', p.coevaluation' ≫ (i.hom ⊗ₘ j.hom) = q.coevaluation' ∧
      (j.hom ⊗ₘ i.hom) ≫ q.evaluation' = p.evaluation' := by
  let := q
  let q' : ExactPairing X Y' := exactPairingCongrLeft i
  obtain ⟨j, ⟨h₁, h₂⟩, _⟩ := existsUnique_rightDualIso p q'
  refine ⟨j, ?_, ?_⟩
  · change _ = q.coevaluation' ≫ i.inv ▷ Y' at h₁
    rw [tensorHom_def', ← Category.assoc, h₁, Category.assoc, ← comp_whiskerRight]
    simp
  · rw [tensorHom_def, Category.assoc]
    exact h₂

/-- Transporting `Y` by `j` determines `i` on its left dual. -/
theorem exists_pairing_left (j : Y ≅ Y') :
    ∃ i : X ≅ X', p.coevaluation' ≫ (i.hom ⊗ₘ j.hom) = q.coevaluation' ∧
      (j.hom ⊗ₘ i.hom) ≫ q.evaluation' = p.evaluation' := by
  let := q
  let q' : ExactPairing X' Y := exactPairingCongrRight j
  obtain ⟨i, ⟨h₁, h₂⟩, _⟩ := existsUnique_leftDualIso p q'
  refine ⟨i, ?_, ?_⟩
  · change _ = q.coevaluation' ≫ X' ◁ j.inv at h₁
    rw [tensorHom_def, ← Category.assoc, h₁, Category.assoc, ← whiskerLeft_comp]
    simp
  · rw [tensorHom_def', Category.assoc]
    exact h₂

/-- Cancelling a coevaluation after fixing the isomorphism on `X`. -/
theorem pairing_right_ext (i : X ≅ X') {f g : Y ⟶ Y'}
    (h : p.coevaluation' ≫ (i.hom ⊗ₘ f) = p.coevaluation' ≫ (i.hom ⊗ₘ g)) : f = g := by
  let := p
  rw [tensorHom_def', tensorHom_def', ← Category.assoc, ← Category.assoc, cancel_mono] at h
  change η_ X Y ≫ X ◁ f = η_ X Y ≫ X ◁ g at h
  apply (cancel_epi (ρ_ Y).hom).mp
  simpa only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using
    congrArg (tensorLeftHomEquiv (𝟙_ C) X Y Y').symm h

/-- Cancelling a coevaluation after fixing the isomorphism on `Y`. -/
theorem pairing_left_ext (j : Y ≅ Y') {f g : X ⟶ X'}
    (h : p.coevaluation' ≫ (f ⊗ₘ j.hom) = p.coevaluation' ≫ (g ⊗ₘ j.hom)) : f = g := by
  let := p
  rw [tensorHom_def, tensorHom_def, ← Category.assoc, ← Category.assoc, cancel_mono] at h
  change η_ X Y ≫ f ▷ Y = η_ X Y ≫ g ▷ Y at h
  apply (cancel_epi (λ_ X).hom).mp
  simpa only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] using
    congrArg (tensorRightHomEquiv (𝟙_ C) X Y X').symm h

end CatLib
