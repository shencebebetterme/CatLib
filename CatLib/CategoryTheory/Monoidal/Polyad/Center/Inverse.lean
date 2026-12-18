/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:32:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Tensor
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Invertibility of graded crossings -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
/-- The dual crossing supplies an inverse even when the objects on
the two sides of a crossing live in different components. -/
theorem iso_of_dual [ExactPairing B A] (f : X ⊗ A ⟶ A ⊗ Y) (d : Y ⊗ B ⟶ B ⊗ X)
    (cap : seq f d ≫ ε_ B A ▷ X = X ◁ ε_ B A ≫ empty X)
    (cup : Y ◁ η_ B A ≫ seq d f = empty Y ≫ η_ B A ▷ Y) : IsIso f := by
  let i : A ⊗ Y ⟶ X ⊗ A :=
    (ρ_ _).inv ≫ (A ⊗ Y) ◁ η_ B A ⊗≫ (A ◁ d) ▷ A ⊗≫ ε_ B A ▷ (X ⊗ A) ⊗≫ 𝟙 _
  refine ⟨i,?_,?_⟩
  · calc
      _ = 𝟙 _ ⊗≫ (f ▷ (𝟙_ C) ≫ (A ⊗ Y) ◁ η_ B A) ⊗≫
          (A ◁ d) ▷ A ⊗≫ ε_ B A ▷ (X ⊗ A) ⊗≫ 𝟙 _ := by unfold i; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ η_ B A ⊗≫ (seq f d ≫ ε_ B A ▷ X) ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange,seq]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (A ◁ η_ B A ⊗≫ ε_ B A ▷ A) ⊗≫ 𝟙 _ := by
        rw [cap,empty]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (A ⊗ Y) ◁ η_ B A ⊗≫ (A ◁ d) ▷ A ⊗≫
          (ε_ B A ▷ (X ⊗ A) ≫ (𝟙_ C) ◁ f) ⊗≫ 𝟙 _ := by unfold i; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (Y ◁ η_ B A ≫ seq d f) ⊗≫ ε_ B A ▷ (A ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange,seq]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ B A ⊗≫ ε_ B A ▷ A) ▷ Y ⊗≫ 𝟙 _ := by
        rw [cup,empty]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable [RightRigidCategory C] [LeftRigidCategory C]

class DualClosed (S : GradedCentralizer G C) : Prop where
  left {g : G} {A : C} : S.P g A → S.P g⁻¹ (ᘁA : C)
  right {g : G} {A : C} : S.P g A → S.P g⁻¹ (Aᘁ : C)

variable [S.DualClosed]

instance cross_iso (p : g * h = k) (X : C) (a : S.P g A) : IsIso (S.cross p X a) := by
  have q : g⁻¹ * k = h := by rw [← p,inv_mul_cancel_left]
  have b := DualClosed.left (S := S) a
  apply iso_of_dual _ (S.cross q X b)
  · rw [← S.cross_tensor p (inv_mul_cancel g) (one_mul h) q,← S.cross_nat _ _ _ S.one,S.cross_one]
  · rw [← S.cross_tensor q (mul_inv_cancel g) (one_mul k) p,S.cross_nat _ _ S.one,S.cross_one]

end CatLib.GradedCentralizer
