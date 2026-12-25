/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:04:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Naturality


/-! # The five balanced projections of an ordinary fourfold product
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

variable (W X Y Z : ModuleObjects k K C)

def ll : ((W.obj ⊗ X.obj) ⊗ Y.obj) ⊗ Z.obj ⟶ (tensor (tensor (tensor W X) Y) Z).obj :=
  l W X Y ▷ Z.obj ≫ q (tensor (tensor W X) Y) Z

def lr : (W.obj ⊗ X.obj ⊗ Y.obj) ⊗ Z.obj ⟶ (tensor (tensor W (tensor X Y)) Z).obj :=
  r W X Y ▷ Z.obj ≫ q (tensor W (tensor X Y)) Z

def rl : W.obj ⊗ (X.obj ⊗ Y.obj) ⊗ Z.obj ⟶ (tensor W (tensor (tensor X Y) Z)).obj :=
  W.obj ◁ l X Y Z ≫ q W (tensor (tensor X Y) Z)

def rr : W.obj ⊗ X.obj ⊗ Y.obj ⊗ Z.obj ⟶ (tensor W (tensor X (tensor Y Z))).obj :=
  W.obj ◁ r X Y Z ≫ q W (tensor X (tensor Y Z))

def middle : (W.obj ⊗ X.obj) ⊗ (Y.obj ⊗ Z.obj) ⟶ (tensor (tensor W X) (tensor Y Z)).obj :=
  (q W X ⊗ₘ q Y Z) ≫ q (tensor W X) (tensor Y Z)

theorem ll_eq : ll W X Y Z = q W X ▷ Y.obj ▷ Z.obj ≫ l (tensor W X) Y Z := by
  rw [ll, l, comp_whiskerRight_assoc, l]

theorem lr_eq : lr W X Y Z = (W.obj ◁ q X Y) ▷ Z.obj ≫ l W (tensor X Y) Z := by
  rw [lr, r, comp_whiskerRight_assoc, l]

theorem rl_eq : rl W X Y Z = W.obj ◁ q X Y ▷ Z.obj ≫ r W (tensor X Y) Z := by
  rw [rl, l, whiskerLeft_comp_assoc, r]

theorem rr_eq : rr W X Y Z = W.obj ◁ X.obj ◁ q Y Z ≫ r W X (tensor Y Z) := by
  rw [rr, r, whiskerLeft_comp_assoc, r]

theorem middle_eq : middle W X Y Z = q W X ▷ (Y.obj ⊗ Z.obj) ≫ r (tensor W X) Y Z := by
  rw [middle, tensorHom_def_assoc, r]

theorem middle_eq' : middle W X Y Z = (W.obj ⊗ X.obj) ◁ q Y Z ≫ l W X (tensor Y Z) := by
  rw [middle, tensorHom_def'_assoc, l]

variable [∀ A : C, PreservesFiniteColimits (tensorRight A)]

instance ll_epi : Epi (ll W X Y Z) := by
  have h : Epi (q W X ▷ Y.obj ▷ Z.obj) :=
    map_q_epi (tensorRight Y.obj ⋙ tensorRight Z.obj) W X
  rw [ll_eq]
  infer_instance

end CatLib.ModuleObjects.Balanced
