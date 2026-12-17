/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:11:32 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Representables

/-! # Reassociating products of ind-objects

Whiskering preserves colimits. Thus maps out of either bracketing of a
triple are determined by triples of representable points. We construct
both directions of the associator from the original associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)
variable [HasFiniteColimits C] [MonoidalCategory C]
    {A A' B B' D : C} {X X' Y Y' Z : Ind C}

variable [LeftRigidCategory C] [BraidedCategory C] {W : Ind C}

omit [LeftRigidCategory C] [BraidedCategory C] in
@[reassoc] theorem pair_tensorR (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair (𝟙 _) y ≫ (tensorR Y).map x = pair x y := by
  change pair _ _ ≫ push x (𝟙 Y) = _
  rw [pair_push, Category.id_comp, Category.comp_id]

omit [LeftRigidCategory C] [BraidedCategory C] in
@[reassoc] theorem pair_tensorL (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair x (𝟙 _) ≫ (tensorL X).map y = pair x y := by
  change pair _ _ ≫ push (𝟙 X) y = _
  rw [pair_push, Category.id_comp, Category.comp_id]

theorem tripleLeft_ext {f g : product (product X Y) Z ⟶ W}
    (h : ∀ (A B D : C) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z),
      pair (pair x y) z ≫ f = pair (pair x y) z ≫ g) : f = g := by
  apply pair_ext (tensorR Z)
  intro A B x y
  apply repLeft_ext
  intro D z
  rw [pair_tensorR_assoc, pair_tensorR_assoc, h]

omit [BraidedCategory C] in
theorem tripleRight_ext {f g : product X (product Y Z) ⟶ W}
    (h : ∀ (A B D : C) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z),
      pair x (pair y z) ≫ f = pair x (pair y z) ≫ g) : f = g := by
  apply pair_ext (tensorL X)
  intro B D y z
  apply repRight_ext
  intro A x
  rw [pair_tensorL_assoc, pair_tensorL_assoc, h]

section
omit [LeftRigidCategory C] [BraidedCategory C]

def assocOnPair (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (Z : Ind C) :
    product ((J).obj (A ⊗ B)) Z ⟶ product X (product Y Z) :=
  repLeftDesc _ (fun D z => (J).map (α_ A B D).hom ≫ pair x (pair y z)) (by
    intros
    rw [← Functor.map_comp_assoc, associator_naturality_right, Functor.map_comp,
      Category.assoc, pair_pre_right, pair_pre_right])

@[reassoc] theorem pair_assocOnPair (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z) :
    pair (𝟙 _) z ≫ assocOnPair x y Z = (J).map (α_ A B D).hom ≫ pair x (pair y z) := by
  rw [assocOnPair, pair_repLeftDesc]

def assocInvOnPair (X : Ind C) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z) :
    product X ((J).obj (B ⊗ D)) ⟶ product (product X Y) Z :=
  repRightDesc _ (fun A x => (J).map (α_ A B D).inv ≫ pair (pair x y) z) (by
    intros
    rw [← Functor.map_comp_assoc, associator_inv_naturality_left, Functor.map_comp,
      Category.assoc, pair_pre_left, pair_pre_left])

@[reassoc] theorem pair_assocInvOnPair (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z) :
    pair x (𝟙 _) ≫ assocInvOnPair X y z = (J).map (α_ A B D).inv ≫ pair (pair x y) z := by
  rw [assocInvOnPair, pair_repRightDesc]

end

def assoc (X Y Z : Ind C) : product (product X Y) Z ⟶ product X (product Y Z) :=
  pairDesc (tensorR Z) (fun _ _ x y => assocOnPair x y Z)
    (by
      intro A A' B a x y
      apply repLeft_ext
      intro D z
      rw [pair_tensorR_assoc, ← Category.comp_id ((J).map (a ▷ B)), ← pair_pre_left_assoc,
        pair_assocOnPair, pair_assocOnPair, ← Functor.map_comp_assoc,
        associator_naturality_left, Functor.map_comp, Category.assoc, pair_pre_left])
    (by
      intro A B B' b x y
      apply repLeft_ext
      intro D z
      rw [pair_tensorR_assoc, ← Category.comp_id ((J).map (A ◁ b)), ← pair_pre_left_assoc,
        pair_assocOnPair, pair_assocOnPair, ← Functor.map_comp_assoc,
        associator_naturality_middle, Functor.map_comp, Category.assoc, pair_pre_right,
        pair_pre_left])

@[reassoc] theorem pair_assoc (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z) :
    pair (pair x y) z ≫ assoc X Y Z = (J).map (α_ A B D).hom ≫ pair x (pair y z) := by
  rw [← pair_tensorR (pair x y), Category.assoc, assoc, pair_pairDesc, pair_assocOnPair]

def assocInv (X Y Z : Ind C) : product X (product Y Z) ⟶ product (product X Y) Z :=
  pairDesc (tensorL X) (fun _ _ y z => assocInvOnPair X y z)
    (by
      intro B B' D b y z
      apply repRight_ext
      intro A x
      rw [pair_tensorL_assoc, ← Category.comp_id ((J).map (b ▷ D)), ← pair_pre_right_assoc,
        pair_assocInvOnPair, pair_assocInvOnPair, ← Functor.map_comp_assoc,
        associator_inv_naturality_middle, Functor.map_comp, Category.assoc, pair_pre_left,
        pair_pre_right])
    (by
      intro B D D' d y z
      apply repRight_ext
      intro A x
      rw [pair_tensorL_assoc, ← Category.comp_id ((J).map (B ◁ d)), ← pair_pre_right_assoc,
        pair_assocInvOnPair, pair_assocInvOnPair, ← Functor.map_comp_assoc,
        associator_inv_naturality_right, Functor.map_comp, Category.assoc, pair_pre_right])

omit [BraidedCategory C] in
@[reassoc] theorem pair_assocInv (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (z : (J).obj D ⟶ Z) :
    pair x (pair y z) ≫ assocInv X Y Z = (J).map (α_ A B D).inv ≫ pair (pair x y) z := by
  rw [← pair_tensorL x (pair y z), Category.assoc, assocInv, pair_pairDesc, pair_assocInvOnPair]

def assocIso (X Y Z : Ind C) : product (product X Y) Z ≅ product X (product Y Z) where
  hom := assoc X Y Z
  inv := assocInv X Y Z
  hom_inv_id := by
    apply tripleLeft_ext
    intros
    rw [pair_assoc_assoc, pair_assocInv, ← Functor.map_comp_assoc, Iso.hom_inv_id, (J).map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply tripleRight_ext
    intros
    rw [pair_assocInv_assoc, pair_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, (J).map_id,
      Category.id_comp, Category.comp_id]

end CatLib.IndTensor
