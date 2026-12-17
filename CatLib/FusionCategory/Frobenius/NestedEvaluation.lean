/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:51:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Nested evaluation for the diagonal action

These are the contractions in the original category in §8.1 of Hexagon
2612.01644v2. The reversed order on the second factor of the external product
accounts for the order of the two tensor factors in the iteration formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A A' X X' Y Y' : C}

/-- Contract the middle pair, preserving the two outer positions. -/
def innerContraction (X Y : C) (e : A ⊗ A' ⟶ 𝟙_ C) :
    (X ⊗ A) ⊗ (A' ⊗ Y) ⟶ X ⊗ Y :=
  𝟙 _ ⊗≫ X ◁ e ▷ Y ⊗≫ 𝟙 _

@[reassoc]
theorem innerContraction_left (x : X ⟶ X') (e : A ⊗ A' ⟶ 𝟙_ C) (Y : C) :
    x ▷ A ▷ (A' ⊗ Y) ≫ innerContraction X' Y e = innerContraction X Y e ≫ x ▷ Y := by
  unfold innerContraction
  calc
    _ = 𝟙 _ ⊗≫ (x ▷ ((A ⊗ A') ⊗ Y) ≫ X' ◁ e ▷ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

@[reassoc]
theorem innerContraction_right (y : Y ⟶ Y') (e : A ⊗ A' ⟶ 𝟙_ C) (X : C) :
    (X ⊗ A) ◁ A' ◁ y ≫ innerContraction X Y' e =
      innerContraction X Y e ≫ X ◁ y := by
  unfold innerContraction
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((A ⊗ A') ◁ y ≫ e ▷ Y') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

@[reassoc]
theorem innerContraction_map (x : X ⟶ X') (y : Y ⟶ Y') (e : A ⊗ A' ⟶ 𝟙_ C) :
    (x ▷ A ⊗ₘ A' ◁ y) ≫ innerContraction X' Y' e =
      innerContraction X Y e ≫ (x ⊗ₘ y) := by
  rw [tensorHom_def, Category.assoc, innerContraction_right, innerContraction_left_assoc,
    tensorHom_def]

variable [RightRigidCategory C]

/-- Insert the given contraction inside the evaluation of the acting object. -/
def nestedEvaluation (U : C) (e : A ⊗ A' ⟶ 𝟙_ C) :
    ((Uᘁ : C) ⊗ A) ⊗ (A' ⊗ U) ⟶ 𝟙_ C :=
  innerContraction (Uᘁ) U e ≫ ε_ U (Uᘁ)

/-- Contravariance in the two inputs of the internal contraction. -/
theorem nestedEvaluation_natural (U : C) (e : A ⊗ A' ⟶ 𝟙_ C)
    (x : X ⟶ A) (y : Y ⟶ A') :
    ((Uᘁ : C) ◁ x ⊗ₘ y ▷ U) ≫ nestedEvaluation U e =
      nestedEvaluation U ((x ⊗ₘ y) ≫ e) := by
  unfold nestedEvaluation innerContraction
  rw [tensorHom_def, tensorHom_def]
  monoidal

/-- The elementary contraction of a column and a row inserts their
composite in the final position. -/
theorem nestedEvaluation_retract {U V : C} (e : A ⊗ A' ⟶ 𝟙_ C)
    (b : V ⟶ U) (r : U ⟶ V) :
    (bᘁ ▷ A ⊗ₘ A' ◁ r) ≫ nestedEvaluation V e =
      innerContraction (Uᘁ) U e ≫ (Uᘁ : C) ◁ (r ≫ b) ≫ ε_ U (Uᘁ) := by
  rw [nestedEvaluation, innerContraction_map_assoc, tensorHom_def', Category.assoc,
    rightAdjointMate_comp_evaluation, whiskerLeft_comp, Category.assoc]

/-- The expansion in Lemma 8.2 after evaluation. Only a resolution of
the identity is required. The summands need not be simple. -/
theorem nestedEvaluation_sum [Preadditive C] [MonoidalPreadditive C] (U : C)
    (e : A ⊗ A' ⟶ 𝟙_ C) {ι : Type*} [Fintype ι] (Y : ι → C)
    (b : ∀ i, Y i ⟶ U) (r : ∀ i, U ⟶ Y i) (h : ∑ i, r i ≫ b i = 𝟙 U) :
    ∑ i, ((b i)ᘁ ▷ A ⊗ₘ A' ◁ r i) ≫ nestedEvaluation (Y i) e =
      nestedEvaluation U e := by
  simp only [nestedEvaluation_retract]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← whiskerLeft_sum, h, whiskerLeft_id, Category.id_comp, nestedEvaluation]

/-- The action on a pair corresponding to a single evaluation. -/
theorem nestedEvaluation_eval (U V : C) :
    nestedEvaluation U (ε_ V (Vᘁ)) =
      (rightDualTensorIso V U).inv ▷ (V ⊗ U) ≫ ε_ (V ⊗ U) ((V ⊗ U)ᘁ) := by
  have h := rightDualIso_evaluation (HasRightDual.exact (X := V ⊗ U))
    (ExactPairing.tensor (X₁ := V) (Y₁ := Vᘁ) (X₂ := U) (Y₂ := Uᘁ))
  change (rightDualTensorIso V U).hom ▷ (V ⊗ U) ≫ ε_ (V ⊗ U) ((Uᘁ : C) ⊗ (Vᘁ : C)) =
    ε_ (V ⊗ U) ((V ⊗ U)ᘁ) at h
  rw [← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ExactPairing.tensor_evaluation]
  unfold nestedEvaluation innerContraction
  monoidal

/-- Iteration of the action is evaluation over the tensor product in reverse order. -/
theorem nestedEvaluation_tensor (U V : C) (e : A ⊗ A' ⟶ 𝟙_ C) :
    (((α_ (Uᘁ : C) (Vᘁ : C) A).inv ≫ (rightDualTensorIso V U).inv ▷ A) ⊗ₘ
      (α_ A' V U).hom) ≫ nestedEvaluation (V ⊗ U) e =
        nestedEvaluation U (nestedEvaluation V e) := by
  rw [← tensorHom_comp_whiskerRight_assoc, nestedEvaluation, innerContraction_left_assoc,
    ← nestedEvaluation_eval]
  unfold nestedEvaluation innerContraction
  rw [tensorHom_def]
  monoidal

/-- On two test columns the resulting contraction is the original one
followed by a scalar endomorphism of the unit. -/
theorem nestedEvaluation_columns (U : C) (e : A ⊗ A' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ (Uᘁ : C)) (g : 𝟙_ C ⟶ U) :
    (((λ_ A).inv ≫ f ▷ A) ⊗ₘ ((ρ_ A').inv ≫ A' ◁ g)) ≫ nestedEvaluation U e =
      e ≫ (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ ε_ U (Uᘁ) := by
  rw [← tensorHom_comp_tensorHom_assoc, nestedEvaluation, innerContraction_map_assoc]
  unfold innerContraction
  rw [tensorHom_def]
  monoidal

end CatLib.Frobenius
