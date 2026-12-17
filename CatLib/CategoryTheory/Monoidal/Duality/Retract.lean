/-
CatLib adaptation
Authors: Ce Shen
Created: 2026-12-10 00:34:46 +08:00
-/
/-
Copyright (c) 2021 Jakob von Raumer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The triangle calculations adapt the transport of exact pairings in Mathlib.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Duality on retracts

Splitting an idempotent on a dualizable object and its mate on the dual
restricts the cup and cap to an exact pairing of their images.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ExactPairing
open scoped MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]
namespace RetractDuality
variable {X D Y Z : C} [ExactPairing X D] (r : Retract Y X) (s : Retract Z D)
  (mate : η_ X D ≫ X ◁ (s.r ≫ s.i) = η_ X D ≫ (r.r ≫ r.i) ▷ D)

/-- Project both legs of the ambient cup to the chosen retracts. -/
abbrev cup := η_ X D ≫ (r.r ⊗ₘ s.r)

include mate in
private theorem cup_right : cup r s ≫ Y ◁ s.i = η_ X D ≫ r.r ▷ D := by
  dsimp only [cup]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, ← whisker_exchange,
    ← Category.assoc (X ◁ s.r), ← whiskerLeft_comp, ← Category.assoc, mate,
    Category.assoc, ← comp_whiskerRight, Category.assoc, r.retract, Category.comp_id]

include mate in
private theorem cup_left : cup r s ≫ r.i ▷ Z = η_ X D ≫ X ◁ s.r := by
  dsimp only [cup]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, whisker_exchange,
    ← Category.assoc (r.r ▷ D), ← comp_whiskerRight, ← Category.assoc, ← mate,
    Category.assoc, ← whiskerLeft_comp, Category.assoc, s.retract, Category.comp_id]

/-- The cup `(r_X ⊗ r_D) ∘ η` and cap `ε ∘ (i_D ⊗ i_X)` form an exact pairing
when the two split projectors agree across the ambient cup. -/
@[instance_reducible] def restrictPairing : ExactPairing Y Z where
  coevaluation' := cup r s
  evaluation' := (s.i ⊗ₘ r.i) ≫ ε_ X D
  evaluation_coevaluation' := by
    calc
      _ = (cup r s ≫ Y ◁ s.i) ▷ Y ⊗≫ (Y ◁ (D ◁ r.i) ≫ Y ◁ ε_ X D) := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = η_ X D ▷ Y ⊗≫ (r.r ▷ (D ⊗ Y) ≫ Y ◁ (D ◁ r.i)) ⊗≫ Y ◁ ε_ X D := by
        rw [cup_right r s mate]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ X D ▷ Y ≫ (X ⊗ D) ◁ r.i) ⊗≫
          (r.r ▷ (D ⊗ X) ≫ Y ◁ ε_ X D) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ r.i ⊗≫ (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ⊗≫ r.r ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (r.i ≫ r.r) ⊗≫ 𝟙 _ := by rw [evaluation_coevaluation'']; monoidal
      _ = _ := by rw [r.retract]; monoidal
  coevaluation_evaluation' := by
    calc
      _ = Z ◁ (cup r s ≫ r.i ▷ Z) ⊗≫ (s.i ▷ X ≫ ε_ X D) ▷ Z := by
        rw [MonoidalCategory.tensorHom_def']; monoidal
      _ = Z ◁ η_ X D ⊗≫ (Z ◁ (X ◁ s.r) ≫ s.i ▷ (X ⊗ Z)) ⊗≫ ε_ X D ▷ Z := by
        rw [cup_left r s mate]; monoidal
      _ = 𝟙 _ ⊗≫ (Z ◁ η_ X D ≫ s.i ▷ (X ⊗ D)) ⊗≫
          ((D ⊗ X) ◁ s.r ≫ ε_ X D ▷ Z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ s.i ⊗≫ (D ◁ η_ X D ⊗≫ ε_ X D ▷ D) ⊗≫ s.r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (s.i ≫ s.r) ⊗≫ 𝟙 _ := by rw [coevaluation_evaluation'']; monoidal
      _ = _ := by rw [s.retract]; monoidal

variable [IsIdempotentComplete C]

/-- A retract of a right-dualizable object has right dual the image of the mate projector. -/
@[instance_reducible] def rightDual [HasRightDual X] (p : Retract Y X) : HasRightDual Y := by
  refine Classical.choice (α := HasRightDual Y) ?_
  let e := p.r ≫ p.i
  have he : e ≫ e = e := by simp [e, Category.assoc, p.retract_assoc]
  have hdual : eᘁ ≫ eᘁ = eᘁ := by rw [← comp_rightAdjointMate, he]
  obtain ⟨Z, i, q, split, proj⟩ := IsIdempotentComplete.idempotents_split _ _ hdual
  refine Nonempty.intro { rightDual := Z, exact := ?_ }
  exact restrictPairing p ⟨i,q,split⟩ (by
    change _ ≫ _ ◁ (q ≫ i) = _; rw [proj]; exact coevaluation_comp_rightAdjointMate e)

/-- A retract of a left-dualizable object has left dual the image of the left mate projector. -/
@[instance_reducible] def leftDual [HasLeftDual X] (p : Retract Y X) : HasLeftDual Y := by
  refine Classical.choice (α := HasLeftDual Y) ?_
  let e := p.r ≫ p.i
  have he : e ≫ e = e := by simp [e, Category.assoc, p.retract_assoc]
  have hdual : (ᘁe) ≫ (ᘁe) = ᘁe := by rw [← comp_leftAdjointMate, he]
  obtain ⟨Z, i, q, split, proj⟩ := IsIdempotentComplete.idempotents_split _ _ hdual
  refine Nonempty.intro { leftDual := Z, exact := ?_ }
  exact restrictPairing ⟨i,q,split⟩ p (by
    change _ = _ ≫ (q ≫ i) ▷ _; rw [proj]; exact (coevaluation_comp_leftAdjointMate e).symm)

end RetractDuality
end CatLib
