/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:03:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Unitors
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Associator


/-! # Naturality of the associativity and unit constraints
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable {W X Y Z U V : ModuleObjects k K C}

@[reassoc] theorem leftGen_map (A : C) (f : W ⟶ X) :
    leftGen A W ≫ hom (map (𝟙 (free A)) f) = A ◁ hom f ≫ leftGen A X := by
  rw [leftGen, leftGen, assoc, q_left, whisker_exchange_assoc]

@[reassoc] theorem rightGen_map (f : W ⟶ X) (A : C) :
    rightGen W A ≫ hom (map f (𝟙 (free A))) = hom f ▷ A ≫ rightGen X A := by
  rw [rightGen, rightGen, assoc, q_right, whisker_exchange_assoc]

@[reassoc] theorem left_natural (f : W ⟶ X) :
    map (𝟙 (unit k K C)) f ≫ (leftUnit X).hom = (leftUnit W).hom ≫ f := by
  apply ext
  apply (cancel_epi (leftGen (𝟙_ C) W)).mp
  rw [hom_comp, hom_comp, leftGen_map_assoc, leftGen_unit, leftGen_unit_assoc, leftUnitor_naturality]

@[reassoc] theorem right_natural (f : W ⟶ X) :
    map f (𝟙 (unit k K C)) ≫ (rightUnit X).hom = (rightUnit W).hom ≫ f := by
  apply ext
  apply (cancel_epi (rightGen W (𝟙_ C))).mp
  rw [hom_comp, hom_comp, rightGen_map_assoc, rightGen_unit, rightGen_unit_assoc,
    rightUnitor_naturality]

@[reassoc] theorem l_map (f : W ⟶ X) (g : Y ⟶ Z) (h : U ⟶ V) :
    l W Y U ≫ hom (map (map f g) h) = ((hom f ⊗ₘ hom g) ⊗ₘ hom h) ≫ l X Z V := by
  rw [l, assoc, q_map, whiskerRight_comp_tensorHom_assoc, q_map, l,
    tensorHom_comp_whiskerRight_assoc]

@[reassoc] theorem r_map (f : W ⟶ X) (g : Y ⟶ Z) (h : U ⟶ V) :
    r W Y U ≫ hom (map f (map g h)) = (hom f ⊗ₘ (hom g ⊗ₘ hom h)) ≫ r X Z V := by
  rw [r, assoc, q_map, whiskerLeft_comp_tensorHom_assoc, q_map, r,
    tensorHom_comp_whiskerLeft_assoc]

variable [∀ A : C, PreservesFiniteColimits (tensorLeft A)]
  [∀ A : C, PreservesFiniteColimits (tensorRight A)]

@[reassoc] theorem assoc_natural (f : W ⟶ X) (g : Y ⟶ Z) (h : U ⟶ V) :
    map (map f g) h ≫ (associativity X Z V).hom =
      (associativity W Y U).hom ≫ map f (map g h) := by
  apply ext
  apply (cancel_epi (l W Y U)).mp
  rw [hom_comp, hom_comp, l_map_assoc, l_assoc, l_assoc_assoc, r_map, associator_naturality_assoc]

end CatLib.ModuleObjects.Balanced
