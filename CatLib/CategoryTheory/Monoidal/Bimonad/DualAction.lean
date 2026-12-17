/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:27:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Basic

/-! # Uniqueness of compatible actions on an exact pairing

The two triangle identities suffice even for an opmonoidal endofunctor
with no multiplication or unit.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {F : C ⥤ C} [F.OplaxMonoidal] {X Y : C} [ExactPairing X Y]

structure Compatible (F : C ⥤ C) [F.OplaxMonoidal] {X Y : C} [ExactPairing X Y]
    (a : F.obj X ⟶ X) (b : F.obj Y ⟶ Y) : Prop where
  ev : F.map (ε_ X Y) ≫ η F = δ F Y X ≫ (b ⊗ₘ a) ≫ ε_ X Y
  coev : F.map (η_ X Y) ≫ δ F X Y ≫ (a ⊗ₘ b) = η F ≫ η_ X Y

namespace Compatible

variable {a a' : F.obj X ⟶ X} {b b' : F.obj Y ⟶ Y}

theorem right_unique (h : Compatible F a b) (k : Compatible F a b') : b = b' := by
  let u := F.map (ρ_ Y).inv ≫ F.map (Y ◁ η_ X Y) ≫ δ F Y (X ⊗ Y) ≫
    F.obj Y ◁ δ F X Y ≫ (b ⊗ₘ a ⊗ₘ b') ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom
  calc
    b = u := by
      dsimp only [u]
      rw [← δ_natural_right_assoc,whiskerLeft_comp_tensorHom_assoc,
        whiskerLeft_comp_tensorHom_assoc,
        k.coev,tensorHom_def',whiskerLeft_comp,
        Category.assoc,Category.assoc,← right_unitality_assoc,whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc,ExactPairing.coevaluation_evaluation_assoc]
      simp
    _ = b' := by
      dsimp only [u]
      rw [associator_inv_naturality_assoc,associativity_inv_assoc,
        tensorHom_comp_whiskerRight_assoc,whiskerRight_comp_tensorHom_assoc,
        ← Category.assoc (δ F Y X),Category.assoc (δ F Y X),← h.ev,tensorHom_def,
        comp_whiskerRight,Category.assoc,Category.assoc,δ_natural_left_assoc,
        leftUnitor_naturality,left_unitality_hom_assoc,← F.map_comp_assoc,← F.map_comp_assoc,
        ← F.map_comp_assoc,← F.map_comp_assoc,Category.assoc,Category.assoc,Category.assoc,
        ExactPairing.coevaluation_evaluation_assoc]
      simp

theorem left_unique (h : Compatible F a b) (k : Compatible F a' b) : a = a' := by
  let u := F.map (λ_ X).inv ≫ F.map (η_ X Y ▷ X) ≫ δ F (X ⊗ Y) X ≫
    δ F X Y ▷ F.obj X ≫ ((a' ⊗ₘ b) ⊗ₘ a) ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom
  calc
    a = u := by
      dsimp only [u]
      rw [← δ_natural_left_assoc,whiskerRight_comp_tensorHom_assoc,
        whiskerRight_comp_tensorHom_assoc,k.coev,tensorHom_def,
        comp_whiskerRight,Category.assoc,Category.assoc,← left_unitality_assoc,
        ← whisker_exchange_assoc,← leftUnitor_inv_naturality_assoc,
        ExactPairing.evaluation_coevaluation_assoc]
      simp
    _ = a' := by
      dsimp only [u]
      rw [associator_naturality_assoc,associativity_assoc,
        tensorHom_comp_whiskerLeft_assoc,whiskerLeft_comp_tensorHom_assoc,
        ← h.ev,tensorHom_def',whiskerLeft_comp,Category.assoc,Category.assoc,
        δ_natural_right_assoc,rightUnitor_naturality,right_unitality_hom_assoc,
        ← F.map_comp_assoc,← F.map_comp_assoc,← F.map_comp_assoc,← F.map_comp_assoc,
        Category.assoc,Category.assoc,Category.assoc,ExactPairing.evaluation_coevaluation_assoc]
      simp

end Compatible
end CatLib.Bimonad
