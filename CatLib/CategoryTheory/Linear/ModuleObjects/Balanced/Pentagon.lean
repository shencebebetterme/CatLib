/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:04:48 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Four


/-! # The pentagon after balancing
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
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

variable (W X Y Z : ModuleObjects k K C)

@[reassoc] theorem first_edge :
    ll W X Y Z ≫ hom (map (associativity W X Y).hom (𝟙 Z)) =
      (α_ W.obj X.obj Y.obj).hom ▷ Z.obj ≫ lr W X Y Z := by
  rw [ll, assoc, q_right, ← comp_whiskerRight_assoc, l_assoc, comp_whiskerRight_assoc, lr]

@[reassoc] theorem second_edge :
    lr W X Y Z ≫ hom (associativity W (tensor X Y) Z).hom =
      (α_ W.obj (X.obj ⊗ Y.obj) Z.obj).hom ≫ rl W X Y Z := by
  rw [lr_eq, assoc, l_assoc, associator_naturality_middle_assoc, rl_eq]

@[reassoc] theorem third_edge :
    rl W X Y Z ≫ hom (map (𝟙 W) (associativity X Y Z).hom) =
      W.obj ◁ (α_ X.obj Y.obj Z.obj).hom ≫ rr W X Y Z := by
  rw [rl, assoc, q_left, ← whiskerLeft_comp_assoc, l_assoc, whiskerLeft_comp_assoc, rr]

@[reassoc] theorem fourth_edge :
    ll W X Y Z ≫ hom (associativity (tensor W X) Y Z).hom =
      (α_ (W.obj ⊗ X.obj) Y.obj Z.obj).hom ≫ middle W X Y Z := by
  rw [ll_eq, assoc, l_assoc, associator_naturality_left_assoc, middle_eq]

@[reassoc] theorem fifth_edge :
    middle W X Y Z ≫ hom (associativity W X (tensor Y Z)).hom =
      (α_ W.obj X.obj (Y.obj ⊗ Z.obj)).hom ≫ rr W X Y Z := by
  rw [middle_eq', assoc, l_assoc, associator_naturality_right_assoc, rr_eq]

theorem pentagon_law :
    map (associativity W X Y).hom (𝟙 Z) ≫ (associativity W (tensor X Y) Z).hom ≫
      map (𝟙 W) (associativity X Y Z).hom =
    (associativity (tensor W X) Y Z).hom ≫ (associativity W X (tensor Y Z)).hom := by
  apply ext
  apply (cancel_epi (ll W X Y Z)).mp
  rw [hom_comp, hom_comp, hom_comp, first_edge_assoc, second_edge_assoc, third_edge,
    fourth_edge_assoc, fifth_edge, pentagon_assoc]

end CatLib.ModuleObjects.Balanced
