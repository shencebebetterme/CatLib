/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:42:05 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Exact pairings on a quotient and a subobject

Descend a pairing through a quotient on either leg and a subobject on
the other. The two triangle identities are detected after cancellation
of the projection or the inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuotientPairing
open CategoryTheory MonoidalCategory ExactPairing
open scoped MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Q K : C} [ExactPairing X Y]

/-- Descend the first object of the pairing along an epimorphism. -/
@[instance_reducible] def first (p : X ⟶ Q) [Epi p] (i : K ⟶ Y) [Mono i]
    (cup : 𝟙_ C ⟶ Q ⊗ K) (cap : K ⊗ Q ⟶ 𝟙_ C)
    (hc : cup ≫ Q ◁ i = η_ X Y ≫ p ▷ Y) (he : K ◁ p ≫ cap = i ▷ X ≫ ε_ X Y) :
    ExactPairing Q K where
  coevaluation' := cup
  evaluation' := cap
  evaluation_coevaluation' := by
    have : Epi ((𝟙_ C) ◁ p) := by
      rw [show (𝟙_ C) ◁ p = (λ_ X).hom ≫ p ≫ (λ_ Q).inv by monoidal]
      infer_instance
    apply (cancel_epi ((𝟙_ C) ◁ p)).mp
    calc
      _ = cup ▷ X ⊗≫ Q ◁ (K ◁ p ≫ cap) := by rw [whisker_exchange_assoc]; monoidal
      _ = (cup ≫ Q ◁ i) ▷ X ⊗≫ Q ◁ ε_ X Y := by rw [he]; monoidal
      _ = η_ X Y ▷ X ⊗≫ (p ▷ (Y ⊗ X) ≫ Q ◁ ε_ X Y) := by rw [hc]; monoidal
      _ = (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ≫ p ▷ (𝟙_ C) := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  coevaluation_evaluation' := by
    have : Mono ((𝟙_ C) ◁ i) := by
      rw [show (𝟙_ C) ◁ i = (λ_ K).hom ≫ i ≫ (λ_ Y).inv by monoidal]
      infer_instance
    apply (cancel_mono ((𝟙_ C) ◁ i)).mp
    calc
      _ = K ◁ (cup ≫ Q ◁ i) ⊗≫ cap ▷ Y := by rw [Category.assoc, Category.assoc, ← whisker_exchange]; monoidal
      _ = K ◁ η_ X Y ⊗≫ (K ◁ p ≫ cap) ▷ Y := by rw [hc]; monoidal
      _ = (K ◁ η_ X Y ≫ i ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y := by rw [he]; monoidal
      _ = i ▷ (𝟙_ C) ≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- Descend the second object of the pairing along an epimorphism. -/
@[instance_reducible] def second (p : Y ⟶ Q) [Epi p] (i : K ⟶ X) [Mono i]
    (cup : 𝟙_ C ⟶ K ⊗ Q) (cap : Q ⊗ K ⟶ 𝟙_ C)
    (hc : cup ≫ i ▷ Q = η_ X Y ≫ X ◁ p) (he : p ▷ K ≫ cap = Y ◁ i ≫ ε_ X Y) :
    ExactPairing K Q where
  coevaluation' := cup
  evaluation' := cap
  evaluation_coevaluation' := by
    have : Mono (i ▷ (𝟙_ C)) := by
      rw [show i ▷ (𝟙_ C) = (ρ_ K).hom ≫ i ≫ (ρ_ X).inv by monoidal]
      infer_instance
    apply (cancel_mono (i ▷ (𝟙_ C))).mp
    calc
      _ = (cup ≫ i ▷ Q) ▷ K ⊗≫ X ◁ cap := by rw [Category.assoc, Category.assoc, whisker_exchange]; monoidal
      _ = η_ X Y ▷ K ⊗≫ X ◁ (p ▷ K ≫ cap) := by rw [hc]; monoidal
      _ = (η_ X Y ▷ K ≫ (X ⊗ Y) ◁ i) ⊗≫ X ◁ ε_ X Y := by rw [he]; monoidal
      _ = (𝟙_ C) ◁ i ≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  coevaluation_evaluation' := by
    have : Epi (p ▷ (𝟙_ C)) := by
      rw [show p ▷ (𝟙_ C) = (ρ_ Y).hom ≫ p ≫ (ρ_ Q).inv by monoidal]
      infer_instance
    apply (cancel_epi (p ▷ (𝟙_ C))).mp
    calc
      _ = Y ◁ cup ⊗≫ (p ▷ K ≫ cap) ▷ Q := by rw [← whisker_exchange_assoc]; monoidal
      _ = Y ◁ (cup ≫ i ▷ Q) ⊗≫ ε_ X Y ▷ Q := by rw [he]; monoidal
      _ = Y ◁ η_ X Y ⊗≫ ((Y ⊗ X) ◁ p ≫ ε_ X Y ▷ Q) := by rw [hc]; monoidal
      _ = (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ≫ (𝟙_ C) ◁ p := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal

end CatLib.QuotientPairing
