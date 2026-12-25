/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:01:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Triple


/-! # Universal properties for the two bracketings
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

variable (X Y Z : ModuleObjects k K C) {T : C}

section Left
variable [PreservesFiniteColimits (tensorRight Z.obj)]
  (f : (X.obj ⊗ Y.obj) ⊗ Z.obj ⟶ T)
  (h : ∀ a, (X.ρ a).asHom ▷ Y.obj ▷ Z.obj ≫ f = (X.obj ◁ (Y.ρ a).asHom) ▷ Z.obj ≫ f)
  (g : ∀ a, (X.obj ◁ (Y.ρ a).asHom) ▷ Z.obj ≫ f = (X.obj ⊗ Y.obj) ◁ (Z.ρ a).asHom ≫ f)

def stepL : (tensor X Y).obj ⊗ Z.obj ⟶ T :=
  descMap (tensorRight Z.obj) (M := X) (N := Y) f h

@[reassoc] theorem stepL_fac :
    q X Y ▷ Z.obj ≫ stepL X Y Z f h = f :=
  q_descMap (tensorRight Z.obj) (M := X) (N := Y) f h

include g in
def descL : (tensor (tensor X Y) Z).obj ⟶ T :=
  desc (M := tensor X Y) (N := Z) (stepL X Y Z f h) (by
    intro a
    apply (cancel_epi (q X Y ▷ Z.obj)).mp
    rw [← comp_whiskerRight_assoc, q_action', comp_whiskerRight_assoc, stepL_fac,
      ← whisker_exchange_assoc, stepL_fac, g])

@[reassoc] theorem l_desc : l X Y Z ≫ descL X Y Z f h g = f := by
  rw [l, descL, assoc, q_desc, stepL_fac]
end Left

section Right
variable [PreservesFiniteColimits (tensorLeft X.obj)]
  (f : X.obj ⊗ Y.obj ⊗ Z.obj ⟶ T)
  (h : ∀ a, (X.ρ a).asHom ▷ (Y.obj ⊗ Z.obj) ≫ f = X.obj ◁ (Y.ρ a).asHom ▷ Z.obj ≫ f)
  (g : ∀ a, X.obj ◁ (Y.ρ a).asHom ▷ Z.obj ≫ f = X.obj ◁ Y.obj ◁ (Z.ρ a).asHom ≫ f)

def stepR : X.obj ⊗ (tensor Y Z).obj ⟶ T :=
  descMap (tensorLeft X.obj) (M := Y) (N := Z) f g

@[reassoc] theorem stepR_fac :
    X.obj ◁ q Y Z ≫ stepR X Y Z f g = f :=
  q_descMap (tensorLeft X.obj) (M := Y) (N := Z) f g

include h in
def descR : (tensor X (tensor Y Z)).obj ⟶ T :=
  desc (M := X) (N := tensor Y Z) (stepR X Y Z f g) (by
    intro a
    apply (cancel_epi (X.obj ◁ q Y Z)).mp
    rw [whisker_exchange_assoc, stepR_fac, ← whiskerLeft_comp_assoc, q_action,
      whiskerLeft_comp_assoc, stepR_fac, h])

@[reassoc] theorem r_desc : r X Y Z ≫ descR X Y Z f h g = f := by
  rw [r, descR, assoc, q_desc, stepR_fac]
end Right

end CatLib.ModuleObjects.Balanced
