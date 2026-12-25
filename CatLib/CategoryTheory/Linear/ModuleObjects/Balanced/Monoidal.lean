/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:05:28 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Triangle
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Pentagon


/-! # The monoidal category of module objects over a finite projective commutative algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Tensor over K, with K acting on a single factor. -/
scoped instance monoidal : MonoidalCategory (ModuleObjects k K C) where
  tensorObj := tensor
  whiskerLeft X _ _ g := map (𝟙 X) g
  whiskerRight f Y := map f (𝟙 Y)
  tensorHom f g := map f g
  tensorUnit := unit k K C
  associator X Y Z := associativity X Y Z
  leftUnitor := leftUnit
  rightUnitor := rightUnit
  tensorHom_def := map_def
  id_tensorHom_id := id_map
  tensorHom_comp_tensorHom := map_comp
  whiskerLeft_id := id_map
  id_whiskerRight := id_map
  associator_naturality := assoc_natural
  leftUnitor_naturality := left_natural
  rightUnitor_naturality := right_natural
  pentagon W X Y Z := by exact pentagon_law W X Y Z
  triangle X Y := by exact triangle_law X Y

variable (X Y Z : ModuleObjects k K C) {M N P Q : ModuleObjects k K C}

@[reassoc] theorem q_tensorHom (f : M ⟶ N) (g : P ⟶ Q) :
    q M P ≫ hom (f ⊗ₘ g) = (hom f ⊗ₘ hom g) ≫ q N Q := q_map f g

@[reassoc] theorem q_whiskerLeft (g : M ⟶ N) :
    q X M ≫ hom (X ◁ g) = X.obj ◁ hom g ≫ q X N := q_left X g

@[reassoc] theorem q_whiskerRight (f : M ⟶ N) :
    q M X ≫ hom (f ▷ X) = hom f ▷ X.obj ≫ q N X := q_right f X

@[reassoc] theorem q_associator :
    q X Y ▷ Z.obj ≫ q (X ⊗ Y) Z ≫ hom (α_ X Y Z).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ q Y Z ≫ q X (Y ⊗ Z) :=
  (assoc _ _ _).symm.trans (l_assoc X Y Z)

@[reassoc] theorem q_leftUnitor :
    gen k K (𝟙_ C) ▷ X.obj ≫ q (𝟙_ _) X ≫ hom (λ_ X).hom = (λ_ X.obj).hom :=
  leftUnit_fac X

@[reassoc] theorem q_rightUnitor :
    X.obj ◁ gen k K (𝟙_ C) ≫ q X (𝟙_ _) ≫ hom (ρ_ X).hom = (ρ_ X.obj).hom :=
  rightUnit_fac X

@[reassoc] theorem q_smul (a : K) :
    q X Y ≫ ((X ⊗ Y).ρ a).asHom = (X.ρ a).asHom ▷ Y.obj ≫ q X Y := q_action X Y a

@[reassoc] theorem q_smul' (a : K) :
    q X Y ≫ ((X ⊗ Y).ρ a).asHom = X.obj ◁ (Y.ρ a).asHom ≫ q X Y := q_action' X Y a

end CatLib.ModuleObjects.Balanced
