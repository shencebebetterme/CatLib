/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:22:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Paired

/-! # Uniqueness and composition of crossings compatible with pairings -/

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

theorem vertical_comm {a : X ⊗ A ⟶ A ⊗ X} {b : Y ⊗ A ⟶ A ⊗ Y}
    {c : X ⊗ B ⟶ B ⊗ X} {d : Y ⊗ B ⟶ B ⊗ Y}
    {r : X ⟶ Y} (h : a ≫ A ◁ r = r ▷ A ≫ b) (t : c ≫ B ◁ r = r ▷ B ≫ d) :
    vertical a c ≫ (A ⊗ B) ◁ r = r ▷ (A ⊗ B) ≫ vertical b d := by
  unfold vertical
  rw [assoc,assoc,assoc,assoc,← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc,t,whiskerLeft_comp,assoc,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,h,comp_whiskerRight,assoc,associator_inv_naturality_left_assoc]

theorem vertical_trivial (A B : C) :
    vertical ((λ_ A).hom ≫ (ρ_ A).inv) ((λ_ B).hom ≫ (ρ_ B).inv) =
      (λ_ (A ⊗ B)).hom ≫ (ρ_ (A ⊗ B)).inv := by unfold vertical; monoidal

namespace Across
variable [ExactPairing X Y]
    {f : X ⊗ A ⟶ A ⊗ X} {g : Y ⊗ A ⟶ A ⊗ Y}

theorem one (X Y : C) [ExactPairing X Y] :
    Across ((ρ_ X).hom ≫ (λ_ X).inv) ((ρ_ Y).hom ≫ (λ_ Y).inv) where
  cap := by unfold horizontal; monoidal
  cup := by unfold horizontal; monoidal

theorem tensor {a : X ⊗ B ⟶ B ⊗ X} {b : Y ⊗ B ⟶ B ⊗ Y}
    (h : Across f g) (k : Across a b) :
    Across (vertical f a) (vertical g b) where
  cap := by
    rw [interchange,← vertical_trivial]
    exact vertical_comm h.cap k.cap
  cup := by
    rw [interchange,← assoc _ (ρ_ _).inv,← vertical_trivial]
    exact (vertical_comm ((assoc _ _ _).trans h.cup.symm) ((assoc _ _ _).trans k.cup.symm)).symm

theorem right_unique {q : Y ⊗ A ⟶ A ⊗ Y} (h : Across f g) (k : Across f q) : g = q := by
  calc
    _ = 𝟙 _ ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ▷ A ⊗≫ g := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η_ X Y ▷ A ⊗≫ (ε_ X Y ▷ (Y ⊗ A) ≫ (𝟙_ C) ◁ g) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η_ X Y ▷ A ⊗≫ (Y ⊗ X) ◁ g ⊗≫
        (ε_ X Y ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (η_ X Y ▷ A ≫ horizontal f g) ⊗≫
        q ▷ (X ⊗ Y) ⊗≫ A ◁ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by
      rw [← k.cap,horizontal,horizontal]; monoidal
    _ = 𝟙 _ ⊗≫ ((Y ⊗ A) ◁ η_ X Y ≫ q ▷ (X ⊗ Y)) ⊗≫ A ◁ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by
      rw [h.cup]; monoidal
    _ = q ⊗≫ A ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

theorem left_unique {q : X ⊗ A ⟶ A ⊗ X} (h : Across f g) (k : Across q g) : f = q := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ A ⊗≫ f := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ A) ⊗≫ X ◁ (ε_ X Y ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) ⊗≫ f := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ A) ⊗≫ X ◁ horizontal g q ⊗≫
        ((X ⊗ A) ◁ ε_ X Y ≫ f ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by rw [← k.cap]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ (X ⊗ A) ≫ (X ⊗ Y) ◁ q) ⊗≫
        (X ◁ g) ▷ X ⊗≫ f ▷ (Y ⊗ X) ⊗≫ (A ⊗ X) ◁ ε_ X Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange f,horizontal]; monoidal
    _ = q ⊗≫ (η_ X Y ▷ A ≫ horizontal f g) ▷ X ⊗≫ (A ⊗ X) ◁ ε_ X Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange,horizontal]; monoidal
    _ = q ⊗≫ A ◁ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ⊗≫ 𝟙 _ := by rw [h.cup]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Across
end Centralizer
end CatLib.HopfDouble
