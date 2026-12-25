/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:01:25 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.TripleDescent
public import CatLib.CategoryTheory.Linear.ModuleObjects.Change


/-! # The balanced associator and its inverse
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
  [PreservesFiniteColimits (tensorRight Z.obj)] [PreservesFiniteColimits (tensorLeft X.obj)]

def assocHom : (tensor (tensor X Y) Z).obj ⟶ (tensor X (tensor Y Z)).obj :=
  descL X Y Z ((α_ X.obj Y.obj Z.obj).hom ≫ r X Y Z)
    (fun a => by rw [associator_naturality_left_assoc, associator_naturality_middle_assoc, r_first])
    (fun a => by rw [associator_naturality_middle_assoc, associator_naturality_right_assoc, r_last])

def assocInv : (tensor X (tensor Y Z)).obj ⟶ (tensor (tensor X Y) Z).obj :=
  descR X Y Z ((α_ X.obj Y.obj Z.obj).inv ≫ l X Y Z)
    (fun a => by
      rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc, l_first])
    (fun a => by
      rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc, l_last])

omit [PreservesFiniteColimits (tensorLeft X.obj)] in
@[reassoc] theorem l_assocHom : l X Y Z ≫ assocHom X Y Z = (α_ _ _ _).hom ≫ r X Y Z := by
  rw [assocHom, l_desc]

omit [PreservesFiniteColimits (tensorRight Z.obj)] in
@[reassoc] theorem r_assocInv : r X Y Z ≫ assocInv X Y Z = (α_ _ _ _).inv ≫ l X Y Z := by
  rw [assocInv, r_desc]

def assocIso : (tensor (tensor X Y) Z).obj ≅ (tensor X (tensor Y Z)).obj where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := by
    apply (cancel_epi (l X Y Z)).mp
    rw [l_assocHom_assoc, r_assocInv, Iso.hom_inv_id_assoc, comp_id]
  inv_hom_id := by
    apply (cancel_epi (r X Y Z)).mp
    rw [r_assocInv_assoc, l_assocHom, Iso.inv_hom_id_assoc, comp_id]

def associativity : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  isoOfUnderlying (assocIso X Y Z) (fun a => by
    apply (cancel_epi (l X Y Z)).mp
    change _ ≫ _ ≫ assocHom X Y Z = _ ≫ assocHom X Y Z ≫ _
    rw [l_action_assoc, l_assocHom, l_assocHom_assoc, r_action, associator_naturality_left_assoc])

@[reassoc] theorem l_assoc : l X Y Z ≫ hom (associativity X Y Z).hom =
    (α_ _ _ _).hom ≫ r X Y Z := l_assocHom X Y Z

@[reassoc] theorem r_inv : r X Y Z ≫ hom (associativity X Y Z).inv =
    (α_ _ _ _).inv ≫ l X Y Z := r_assocInv X Y Z

end CatLib.ModuleObjects.Balanced
