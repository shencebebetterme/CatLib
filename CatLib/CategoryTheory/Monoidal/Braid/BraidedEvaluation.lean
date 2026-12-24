/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:45:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.PreservesCrossing
public import CatLib.CategoryTheory.Monoidal.Braid.Evaluation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Braid evaluation is braided

It suffices to check the single positive crossing at the generating
strand. The generator acts with the extra unit at the left.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

theorem generated (A : Braid) : TensorClosure (· = strand) A := by
  obtain ⟨n⟩ := A
  induction n with
  | zero => exact .unit
  | succ n ih => exact ih.tensor (.of strand rfl)

/-- The braiding condition on the generator alone. -/
theorem braided_iff {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (F : Braid ⥤ C) [F.Monoidal] :
    (∀ A B, PreservesCrossing F A B) ↔ PreservesCrossing F strand strand := by
  refine ⟨fun h => h _ _, fun h A B => ?_⟩
  exact preservesCrossing_of_generators F (by rintro _ _ rfl rfl; exact h) (generated A) (generated B)

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (X : C)

private theorem trim :
    (ArtinBraid.lastCrossing X (𝟙_ C)).hom ≫ (λ_ X).hom ▷ X =
      (λ_ X).hom ▷ X ≫ (β_ X X).hom := by
  simp only [ArtinBraid.lastCrossing, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc]
  have e : (α_ (𝟙_ C) X X).inv ≫ (λ_ X).hom ▷ X = (λ_ (X ⊗ X)).hom := by monoidal
  rw [e, leftUnitor_naturality, ← Category.assoc]
  monoidal

theorem evaluate_crossing : PreservesCrossing (evaluate X) strand strand := by
  unfold PreservesCrossing
  rw [crossing]
  erw [evaluate_generator X 2 0]
  change (concat X 1 1).hom ≫ (ArtinBraid.lastCrossing X (𝟙_ C)).hom =
    (β_ (𝟙_ C ⊗ X) (𝟙_ C ⊗ X)).hom ≫ (concat X 1 1).hom
  have e : (concat X 1 1).hom = (𝟙_ C ⊗ X) ◁ (λ_ X).hom := by
    change (α_ (𝟙_ C ⊗ X) (𝟙_ C) X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).hom ▷ X = _
    monoidal
  apply (cancel_mono ((λ_ X).hom ▷ X)).mp
  erw [e, Category.assoc, trim, Category.assoc, ← Category.assoc, ← tensorHom_def',
    braiding_naturality]

/-- The strong braided functor determined by the object `X`. -/
instance evaluateBraided : (evaluate X).Braided where
  braided := (braided_iff _).mpr (evaluate_crossing X)

end CatLib.Braid
