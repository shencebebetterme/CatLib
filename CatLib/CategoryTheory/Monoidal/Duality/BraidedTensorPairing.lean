/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:22:50 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Structure

/-! # The tensor product of two pairings in a braided category

Sliding the two evaluations across the crossings only uses naturality.
Neither pairing has to exhibit a categorical dual.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

private def braidThreeLeft (P Q R : C) : P ⊗ (Q ⊗ R) ⟶ R ⊗ (Q ⊗ P) :=
  (α_ P Q R).inv ≫ (β_ P Q).hom ▷ R ≫ (α_ Q P R).hom ≫ Q ◁ (β_ P R).hom ≫
    (α_ Q R P).inv ≫ (β_ Q R).hom ▷ P ≫ (α_ R Q P).hom

private def braidThreeRight (P Q R : C) : P ⊗ (Q ⊗ R) ⟶ R ⊗ (Q ⊗ P) :=
  P ◁ (β_ Q R).hom ≫ (α_ P R Q).inv ≫ (β_ P R).hom ▷ Q ≫ (α_ R P Q).hom ≫ R ◁ (β_ P Q).hom

private theorem braidThree_eq (P Q R : C) : braidThreeLeft P Q R = braidThreeRight P Q R :=
  yang_baxter P Q R

set_option maxHeartbeats 1000000 in
/-- Two applications of the braid relation rearrange a double crossing followed by
the crossing of pairs of strands. -/
private theorem braidFourPairs (A B D E : C) :
    (doubleBraiding A B).hom ▷ (D ⊗ E) ≫ (β_ (A ⊗ B) (D ⊗ E)).hom =
      𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        (D ⊗ B) ◁ (β_ A E).hom ⊗≫ D ◁ (β_ B (E ⊗ A)).hom ⊗≫ 𝟙 _ := by
  calc
    _ = (β_ A B).hom ▷ (D ⊗ E) ⊗≫ (braidThreeLeft B A D) ▷ E ⊗≫
        (D ⊗ A) ◁ (β_ B E).hom ⊗≫ (D ◁ (β_ A E).hom) ▷ B ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_hom (A ⊗ B), braiding_tensor_left_hom, braiding_tensor_left_hom]
      dsimp [braidThreeLeft, doubleBraiding]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        D ◁ braidThreeLeft B A E ⊗≫ 𝟙 _ := by
      rw [braidThree_eq, braiding_tensor_right_hom A B D]
      dsimp [braidThreeRight, braidThreeLeft]; monoidal
    _ = _ := by
      rw [braidThree_eq, braiding_tensor_right_hom B E A]
      dsimp [braidThreeRight]; monoidal

/-- Moving a cap to the other side of a crossing uses braiding naturality. -/
private theorem braid_to_unit {B : C} (A : C) (f : B ⟶ 𝟙_ C) :
    (β_ A B).hom ≫ f ▷ A ≫ (λ_ A).hom = A ◁ f ≫ (ρ_ A).hom := by
  rw [← braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

/-- The pairing on a tensor product evaluates its two middle factors first. -/
def tensorPairing {A B D E : C} (p : E ⊗ A ⟶ 𝟙_ C) (q : D ⊗ B ⟶ 𝟙_ C) :
    (D ⊗ E) ⊗ (A ⊗ B) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ D ◁ (p ▷ B) ⊗≫ q

set_option maxHeartbeats 1000000 in
/-- A double crossing straightens evaluation on a pair of tensor products.
This is the pairing identity underlying the tensor formula for Drinfeld's map. -/
theorem braided_tensorPairing {A B D E : C} (p : E ⊗ A ⟶ 𝟙_ C) (q : D ⊗ B ⟶ 𝟙_ C) :
    (doubleBraiding A B).hom ▷ (D ⊗ E) ≫ (β_ (A ⊗ B) (D ⊗ E)).hom ≫ tensorPairing p q =
      𝟙 _ ⊗≫ (A ◁ ((β_ B D).hom ≫ q)) ▷ E ⊗≫ (β_ A E).hom ⊗≫ p := by
  rw [← Category.assoc, braidFourPairs, tensorPairing]
  calc
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        (D ⊗ B) ◁ (β_ A E).hom ⊗≫ D ◁ ((β_ B (E ⊗ A)).hom ≫ p ▷ B ≫ (λ_ B).hom) ⊗≫ q := by
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ A (B ⊗ D)).hom ▷ E ⊗≫ (β_ B D).hom ▷ (A ⊗ E) ⊗≫
        ((D ⊗ B) ◁ ((β_ A E).hom ≫ p) ≫ q ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [braid_to_unit]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A (B ⊗ D)).hom ≫ ((β_ B D).hom ≫ q) ▷ A ≫ (λ_ A).hom) ▷ E ⊗≫
        (β_ A E).hom ⊗≫ p := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [braid_to_unit]; monoidal

end CatLib.FusionCenter
