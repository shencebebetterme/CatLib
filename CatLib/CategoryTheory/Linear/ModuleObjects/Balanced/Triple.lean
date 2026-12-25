/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:00:38 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Exact
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Map


/-! # Two descriptions of balanced triple products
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

variable (X Y Z : ModuleObjects k K C)

def l : (X.obj ⊗ Y.obj) ⊗ Z.obj ⟶ (tensor (tensor X Y) Z).obj :=
  q X Y ▷ Z.obj ≫ q (tensor X Y) Z

def r : X.obj ⊗ Y.obj ⊗ Z.obj ⟶ (tensor X (tensor Y Z)).obj :=
  X.obj ◁ q Y Z ≫ q X (tensor Y Z)

instance l_epi [PreservesFiniteColimits (tensorRight Z.obj)] : Epi (l X Y Z) := by
  unfold l
  infer_instance

instance r_epi [PreservesFiniteColimits (tensorLeft X.obj)] : Epi (r X Y Z) := by
  unfold r
  infer_instance

@[reassoc] theorem l_action (a : K) :
    l X Y Z ≫ ((tensor (tensor X Y) Z).ρ a).asHom =
      (X.ρ a).asHom ▷ Y.obj ▷ Z.obj ≫ l X Y Z := by
  rw [l, assoc, q_action, ← comp_whiskerRight_assoc, q_action, comp_whiskerRight_assoc]

@[reassoc] theorem l_first (a : K) :
    (X.ρ a).asHom ▷ Y.obj ▷ Z.obj ≫ l X Y Z =
      (X.obj ◁ (Y.ρ a).asHom) ▷ Z.obj ≫ l X Y Z := by
  rw [l, ← comp_whiskerRight_assoc, balance, comp_whiskerRight_assoc]

@[reassoc] theorem l_last (a : K) :
    (X.obj ◁ (Y.ρ a).asHom) ▷ Z.obj ≫ l X Y Z =
      (X.obj ⊗ Y.obj) ◁ (Z.ρ a).asHom ≫ l X Y Z := by
  rw [l, ← comp_whiskerRight_assoc, ← q_action', comp_whiskerRight_assoc, balance,
    whisker_exchange_assoc]

@[reassoc] theorem r_action (a : K) :
    r X Y Z ≫ ((tensor X (tensor Y Z)).ρ a).asHom =
      (X.ρ a).asHom ▷ (Y.obj ⊗ Z.obj) ≫ r X Y Z := by
  rw [r, assoc, q_action, whisker_exchange_assoc]

@[reassoc] theorem r_first (a : K) :
    (X.ρ a).asHom ▷ (Y.obj ⊗ Z.obj) ≫ r X Y Z =
      X.obj ◁ (Y.ρ a).asHom ▷ Z.obj ≫ r X Y Z := by
  rw [r, ← whisker_exchange_assoc, balance X (tensor Y Z), ← whiskerLeft_comp_assoc, q_action,
    whiskerLeft_comp_assoc]

@[reassoc] theorem r_last (a : K) :
    X.obj ◁ (Y.ρ a).asHom ▷ Z.obj ≫ r X Y Z =
      X.obj ◁ Y.obj ◁ (Z.ρ a).asHom ≫ r X Y Z := by
  rw [r, ← whiskerLeft_comp_assoc, balance, whiskerLeft_comp_assoc]

end CatLib.ModuleObjects.Balanced
