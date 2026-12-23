/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:13:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Interchange

/-! # Turning a pair of crossings through a duality -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {A B X Y : C}
set_option maxHeartbeats 800000

/-- Sliding the X strand past a cap and a cup in the other variable. -/
structure Along [ExactPairing A B] (f : X ⊗ A ⟶ A ⊗ X) (g : X ⊗ B ⟶ B ⊗ X) : Prop where
  cap : vertical g f ≫ ε_ A B ▷ X = X ◁ ε_ A B ≫ (ρ_ X).hom ≫ (λ_ X).inv
  cup : X ◁ η_ A B ≫ vertical f g = (ρ_ X).hom ≫ (λ_ X).inv ≫ η_ A B ▷ X

/-- Sliding the A strand past a cap and a cup in the other variable. -/
structure Across [ExactPairing X Y] (f : X ⊗ A ⟶ A ⊗ X) (q : Y ⊗ A ⟶ A ⊗ Y) : Prop where
  cap : horizontal q f ≫ A ◁ ε_ X Y = ε_ X Y ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv
  cup : η_ X Y ▷ A ≫ horizontal f q = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η_ X Y

theorem tensor_cap (X Y A B : C) [ExactPairing X Y] [ExactPairing A B] :
    ε_ (X ⊗ A) (B ⊗ Y) = 𝟙 _ ⊗≫ B ◁ (ε_ X Y ▷ A) ⊗≫ ε_ A B := rfl

theorem tensor_cup (X Y A B : C) [ExactPairing X Y] [ExactPairing A B] :
    η_ (X ⊗ A) (B ⊗ Y) = η_ X Y ⊗≫ (X ◁ η_ A B) ▷ Y ⊗≫ 𝟙 _ := rfl

section Right
variable [ExactPairing X Y] [ExactPairing B A]
    {f : X ⊗ A ⟶ A ⊗ X} {g : X ⊗ B ⟶ B ⊗ X} {q : Y ⊗ A ⟶ A ⊗ Y}

theorem turn_right (h : Along g f)
    (cap : q ▷ (X ⊗ B) ≫ ε_ (X ⊗ B) (A ⊗ Y) = (Y ⊗ A) ◁ g ≫ ε_ (B ⊗ X) (Y ⊗ A))
    (cup : η_ (B ⊗ X) (Y ⊗ A) ≫ (B ⊗ X) ◁ q = η_ (X ⊗ B) (A ⊗ Y) ≫ g ▷ (A ⊗ Y)) :
    Across f q where
  cap := by
    apply (cancel_mono ((ρ_ A).hom ≫ (λ_ A).inv)).mp
    apply (tensorRightHomEquiv _ B A (𝟙_ C)).symm.injective
    dsimp only [tensorRightHomEquiv,Equiv.coe_fn_symm_mk]
    calc
      _ = 𝟙 _ ⊗≫ Y ◁ f ▷ B ⊗≫ (q ▷ (X ⊗ B) ≫ ε_ (X ⊗ B) (A ⊗ Y)) := by
        rw [tensor_cap,horizontal]
        monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (vertical f g ≫ ε_ B A ▷ X) ⊗≫ ε_ X Y := by
        rw [cap]
        rw [tensor_cap,vertical]
        monoidal
      _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ ε_ B A ≫ ε_ X Y ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [h.cap]
        monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  cup := by
    apply (cancel_epi ((ρ_ A).hom ≫ (λ_ A).inv)).mp
    apply (tensorLeftHomEquiv (𝟙_ C) B A _).injective
    dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_mk]
    calc
      _ = (η_ (B ⊗ X) (Y ⊗ A) ≫ (B ⊗ X) ◁ q) ⊗≫ (B ◁ f) ▷ Y ⊗≫ 𝟙 _ := by
        rw [tensor_cup]
        unfold horizontal
        monoidal
      _ = η_ X Y ⊗≫ (X ◁ η_ B A ≫ vertical g f) ▷ Y ⊗≫ 𝟙 _ := by
        rw [cup]
        rw [tensor_cup,vertical]
        monoidal
      _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ X Y ≫ η_ B A ▷ (X ⊗ Y)) ⊗≫ 𝟙 _ := by rw [h.cup]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

end Right
section Left
variable [ExactPairing Y X] [ExactPairing A B]
    {f : X ⊗ A ⟶ A ⊗ X} {g : X ⊗ B ⟶ B ⊗ X} {q : Y ⊗ A ⟶ A ⊗ Y}

theorem turn_left [IsIso g] (h : Along f g)
    (cap : (X ⊗ B) ◁ q ≫ ε_ (A ⊗ Y) (X ⊗ B) = g ▷ (Y ⊗ A) ≫ ε_ (Y ⊗ A) (B ⊗ X))
    (cup : η_ (Y ⊗ A) (B ⊗ X) ≫ q ▷ (B ⊗ X) = η_ (A ⊗ Y) (X ⊗ B) ≫ (A ⊗ Y) ◁ g) :
    Across q f where
  cap := by
    apply (tensorLeftHomEquiv _ A B (𝟙_ C)).symm.injective
    apply (cancel_epi (g ▷ (Y ⊗ A) ≫ (α_ B X (Y ⊗ A)).hom ≫ B ◁ (α_ X Y A).inv)).mp
    dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]
    calc
      _ = (g ▷ (Y ⊗ A) ≫ (B ⊗ X) ◁ q) ⊗≫ (B ◁ f) ▷ Y ⊗≫
          ((B ⊗ A) ◁ ε_ Y X ≫ ε_ A B ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
        unfold horizontal
        monoidal
      _ = (X ⊗ B) ◁ q ⊗≫ (vertical g f ≫ ε_ A B ▷ X) ▷ Y ⊗≫ ε_ Y X := by
        rw [← whisker_exchange,whisker_exchange (ε_ A B)]
        unfold vertical
        monoidal
      _ = (X ⊗ B) ◁ q ≫ ε_ (A ⊗ Y) (X ⊗ B) := by rw [h.cap,tensor_cap]; monoidal
      _ = _ := by rw [cap,tensor_cap]; monoidal
  cup := by
    apply (tensorRightHomEquiv (𝟙_ C) A B _).injective
    apply (cancel_mono ((α_ A (Y ⊗ X) B).hom ≫ A ◁ (α_ Y X B).hom ≫
      (α_ A Y (X ⊗ B)).inv ≫ (A ⊗ Y) ◁ g)).mp
    dsimp only [tensorRightHomEquiv,Equiv.coe_fn_mk]
    calc
      _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ A B ≫ η_ Y X ▷ (A ⊗ B)) ⊗≫
          (Y ◁ f) ▷ B ⊗≫ (q ▷ (X ⊗ B) ≫ (A ⊗ Y) ◁ g) := by
        unfold horizontal
        monoidal
      _ = η_ Y X ⊗≫ Y ◁ (X ◁ η_ A B ≫ vertical f g) ⊗≫ q ▷ (B ⊗ X) := by
        rw [whisker_exchange,← whisker_exchange q]
        unfold vertical
        monoidal
      _ = η_ (Y ⊗ A) (B ⊗ X) ≫ q ▷ (B ⊗ X) := by rw [h.cup,tensor_cup]; monoidal
      _ = _ := by rw [cup,tensor_cup]; monoidal

end Left

variable {f : X ⊗ A ⟶ A ⊗ X} {g : X ⊗ B ⟶ B ⊗ X}
variable [ExactPairing A B]

def backwards (f : X ⊗ A ⟶ A ⊗ X) (B : C) [ExactPairing A B] : B ⊗ X ⟶ X ⊗ B :=
  (ρ_ _).inv ≫ (B ⊗ X) ◁ η_ A B ⊗≫
    (B ◁ f) ▷ B ⊗≫ ε_ A B ▷ (X ⊗ B) ⊗≫ 𝟙 _

theorem Along.isIso (h : Along f g) : IsIso g := by
  refine ⟨backwards f B,?_,?_⟩
  · calc
      _ = 𝟙 _ ⊗≫ (g ▷ (𝟙_ C) ≫ (B ⊗ X) ◁ η_ A B) ⊗≫
          (B ◁ f) ▷ B ⊗≫ ε_ A B ▷ (X ⊗ B) ⊗≫ 𝟙 _ := by unfold backwards; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ B) ◁ η_ A B ⊗≫ (vertical g f ≫ ε_ A B ▷ X) ▷ B ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange,vertical]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ⊗≫ 𝟙 _ := by rw [h.cap]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (B ⊗ X) ◁ η_ A B ⊗≫ (B ◁ f) ▷ B ⊗≫
          (ε_ A B ▷ (X ⊗ B) ≫ (𝟙_ C) ◁ g) ⊗≫ 𝟙 _ := by unfold backwards; monoidal
      _ = 𝟙 _ ⊗≫ B ◁ (X ◁ η_ A B ≫ vertical f g) ⊗≫ ε_ A B ▷ (B ⊗ X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange,vertical]; monoidal
      _ = 𝟙 _ ⊗≫ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ▷ X ⊗≫ 𝟙 _ := by rw [h.cup]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Centralizer
end CatLib.HopfDouble
