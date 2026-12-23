/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:55:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PrebimonoidalBraiding

/-! # Braided separable Frobenius functors are prebimonoidal -/

@[expose] public section
namespace CatLib.Prebimonoidal
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
open BraidedCategory
variable [BraidedCategory C] [BraidedCategory D]

/-- Crossing the first two outputs changes the middle crossing into
a block crossing, by the hexagon. -/
theorem block_cross (A B X Y : C) :
    tensorμ A B X Y ≫ ((β_ A X).hom ⊗ₘ 𝟙 (B ⊗ Y)) =
      (α_ (A ⊗ B) X Y).inv ≫ (β_ (A ⊗ B) X).hom ▷ Y ≫ (α_ X (A ⊗ B) Y).hom ≫
        X ◁ (α_ A B Y).hom ≫ (α_ X A (B ⊗ Y)).inv := by
  have e : (β_ (A ⊗ B) X).hom = (α_ A B X).hom ≫
      A ◁ (β_ B X).hom ≫ (α_ A X B).inv ≫ (β_ A X).hom ▷ B ≫ (α_ X A B).hom := by
    rw [← Category.assoc _ _ (α_ X A B).hom,← Category.assoc _ _ (α_ X A B).hom,
      ← hexagon_reverse]
    simp
  rw [e,tensorμ,tensorHom_id]
  monoidal

theorem block_outer {A B X Y L R M N : C} (p : L ⟶ A ⊗ B) (q : R ⟶ X ⊗ Y)
    (r : X ⊗ A ⟶ M) (s : B ⊗ Y ⟶ N) :
    (p ⊗ₘ q) ≫ tensorμ A B X Y ≫ (((β_ A X).hom ≫ r) ⊗ₘ s) =
      L ◁ q ≫ (α_ L X Y).inv ≫ (β_ L X).hom ▷ Y ≫ (α_ X L Y).hom ≫
        X ◁ (p ▷ Y ≫ (α_ A B Y).hom ≫ A ◁ s) ≫ (α_ X A N).inv ≫ r ▷ N := by
  rw [show ((β_ A X).hom ≫ r) ⊗ₘ s =
    ((β_ A X).hom ⊗ₘ 𝟙 (B ⊗ Y)) ≫ (r ⊗ₘ s) by rw [tensorHom_comp_tensorHom,Category.id_comp],
    ← Category.assoc (tensorμ ..),block_cross,tensorHom_def']
  simp only [Category.assoc,associator_inv_naturality_left_assoc]
  rw [← comp_whiskerRight_assoc,braiding_naturality_left,comp_whiskerRight_assoc,tensorHom_def' r s]
  monoidal

variable (F : C ⥤ D) [F.LaxBraided] [F.OplaxMonoidal] [IsSeparableFrobenius F]

/-- Only braidedness of the lax structure is needed. Separability is in
the direction split followed by merge. -/
theorem preservesMiddle_of_laxBraided : PreservesMiddle F := by
  intro A B X Y
  change (δ F A B ⊗ₘ δ F X Y) ≫ tensorμ _ _ _ _ ≫ (μ F A X ⊗ₘ μ F B Y) =
    conjugate F (tensorμ A B X Y)
  apply (cancel_mono (F.map (β_ A X).hom ⊗ₘ F.map (𝟙 (B ⊗ Y)))).mp
  rw [Category.assoc,Category.assoc,tensorHom_comp_tensorHom,F.map_id,Category.comp_id,
    Functor.LaxBraided.braided,block_outer,IsSeparableFrobenius.frobenius]
  rw [conjugate,Category.assoc,Category.assoc,← F.map_id (B ⊗ Y),δ_natural,← F.map_comp_assoc,
    block_cross]
  simp only [whiskerLeft_comp,Category.assoc,IsSeparableFrobenius.frobenius_inv]
  rw [μ_natural_right_assoc,← Functor.LaxMonoidal.associativity_assoc,
    ← comp_whiskerRight_assoc,← Functor.LaxBraided.braided,comp_whiskerRight_assoc,
    μ_natural_left_assoc,← Functor.LaxMonoidal.associativity_inv_assoc,
    ← whiskerLeft_comp_assoc,IsSeparableFrobenius.separable,whiskerLeft_id,Category.id_comp]
  simp only [Functor.map_comp,Category.assoc]

end CatLib.Prebimonoidal
