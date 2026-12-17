/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:29:04 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingValue
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Sliding a strand across crossings, cups and caps -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

@[reassoc] theorem exchange_natural (X Y : C) {R S : C} (f : R ⟶ S) :
    X ◁ Y ◁ f ≫ exchange X Y S = exchange X Y R ≫ Y ◁ X ◁ f := by
  unfold exchange
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right, Category.assoc, Category.assoc]

@[reassoc] theorem exchange_middle (X : C) {Y Z : C} (f : Y ⟶ Z) (R : C) :
    X ◁ f ▷ R ≫ exchange X Z R = exchange X Y R ≫ f ▷ (X ⊗ R) := by
  unfold exchange
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight, Category.assoc,
    associator_naturality_left, Category.assoc, Category.assoc]

@[reassoc] theorem exchange_cancel (X Y R : C) :
    exchange X Y R ≫ exchange Y X R = 𝟙 _ := by
  unfold exchange
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

@[reassoc] theorem exchange_pair (X Y Z R : C) :
    exchange X Y (Z ⊗ R) ≫ Y ◁ exchange X Z R =
      X ◁ (α_ Y Z R).inv ≫ exchange X (Y ⊗ Z) R ≫ (α_ Y Z (X ⊗ R)).hom := by
  unfold exchange
  rw [braiding_tensor_right_hom]
  monoidal

@[reassoc] theorem exchange_braid (X Y Z R : C) :
    X ◁ exchange Y Z R ≫ exchange X Z (Y ⊗ R) ≫ Z ◁ exchange X Y R =
      exchange X Y (Z ⊗ R) ≫ Y ◁ exchange X Z R ≫ exchange Y Z (X ⊗ R) := by
  rw [exchange_pair, exchange_pair_assoc]
  have step (W : C) : exchange Y Z W =
      (α_ Y Z W).inv ≫ (β_ Y Z).hom ▷ W ≫ (α_ Z Y W).hom := rfl
  rw [step, step]
  simp only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc, exchange_middle_assoc]

@[reassoc] theorem exchange_create (X : C) {Y Z : C} (c : 𝟙_ C ⟶ Y ⊗ Z) (R : C) :
    X ◁ create c R ≫ exchange X Y (Z ⊗ R) ≫ Y ◁ exchange X Z R =
      create c (X ⊗ R) := by
  rw [exchange_pair]
  unfold create
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [exchange_middle_assoc, exchange, braiding_tensorUnit_right]
  monoidal

@[reassoc] theorem exchange_contract (X : C) {Y Z : C} (e : Y ⊗ Z ⟶ 𝟙_ C) (R : C) :
    exchange X Y (Z ⊗ R) ≫ Y ◁ exchange X Z R ≫ contract e (X ⊗ R) =
      X ◁ contract e R := by
  rw [exchange_pair_assoc]
  unfold contract
  rw [Iso.hom_inv_id_assoc, ← exchange_middle_assoc, exchange, braiding_tensorUnit_right]
  monoidal

omit [SymmetricCategory C] in
@[reassoc] theorem create_natural {X Y R S : C} (c : 𝟙_ C ⟶ X ⊗ Y) (f : R ⟶ S) :
    create c R ≫ X ◁ Y ◁ f = f ≫ create c S := by
  unfold create
  rw [Category.assoc, Category.assoc, ← associator_naturality_right,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

omit [SymmetricCategory C] in
@[reassoc] theorem contract_natural {X Y R S : C} (e : X ⊗ Y ⟶ 𝟙_ C) (f : R ⟶ S) :
    X ◁ Y ◁ f ≫ contract e S = contract e R ≫ f := by
  unfold contract
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, Category.assoc, Category.assoc]

@[reassoc] theorem exchange_cap {X Y : C} (e : Y ⊗ X ⟶ 𝟙_ C) (R : C) :
    exchange X Y R ≫ contract e R = contract ((β_ X Y).hom ≫ e) R := by
  unfold exchange contract
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

@[reassoc] theorem cup_exchange {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (R : C) :
    create c R ≫ exchange X Y R = create (c ≫ (β_ X Y).hom) R := by
  unfold exchange create
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

omit [SymmetricCategory C] in
@[reassoc] theorem create_contract {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y)
    (e : X ⊗ Y ⟶ 𝟙_ C) (R : C) :
    create c R ≫ contract e R = (λ_ R).inv ≫ (c ≫ e) ▷ R ≫ (λ_ R).hom := by
  unfold create contract
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

omit [SymmetricCategory C] in
@[reassoc] theorem snake_first {X Y : C} [ExactPairing X Y] (R : C) :
    create (η_ X Y) (X ⊗ R) ≫ X ◁ contract (ε_ X Y) R = 𝟙 _ := by
  calc
    _ = (λ_ X).inv ▷ R ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ▷ R ≫
        (ρ_ X).hom ▷ R := by unfold create contract; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal_coherence

omit [SymmetricCategory C] in
@[reassoc] theorem snake_second {X Y : C} [ExactPairing X Y] (R : C) :
    Y ◁ create (η_ X Y) R ≫ contract (ε_ X Y) (Y ⊗ R) = 𝟙 _ := by
  calc
    _ = (ρ_ Y).inv ▷ R ≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ▷ R ≫
        (λ_ Y).hom ▷ R := by unfold create contract; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal_coherence

end CatLib.OrientedBrauer
