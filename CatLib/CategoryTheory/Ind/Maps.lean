/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:08:55 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Product
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Bifunctoriality and the crossing on ind-objects -/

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

open BraidedCategory

section
variable (s : ∀ (A B : C), (Ind.yoneda.obj A ⟶ X) → (Ind.yoneda.obj B ⟶ Y) →
      (Ind.yoneda.obj (A ⊗ B) ⟶ Z))
    (l : ∀ (A A' B : C) (a : A' ⟶ A) (x : Ind.yoneda.obj A ⟶ X) (y : Ind.yoneda.obj B ⟶ Y),
      Ind.yoneda.map (a ▷ B) ≫ s A B x y = s A' B (Ind.yoneda.map a ≫ x) y)
    (r : ∀ (A B B' : C) (b : B' ⟶ B) (x : Ind.yoneda.obj A ⟶ X) (y : Ind.yoneda.obj B ⟶ Y),
      Ind.yoneda.map (A ◁ b) ≫ s A B x y = s A B' x (Ind.yoneda.map b ≫ y))

def productDesc : product X Y ⟶ Z := pairDesc (𝟭 _) s l r

@[reassoc] theorem pair_productDesc (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair x y ≫ productDesc s l r = s A B x y :=
  pair_pairDesc (𝟭 _) s l r x y

end

/-- The two-variable action on maps. -/
def push (f : X ⟶ X') (g : Y ⟶ Y') : product X Y ⟶ product X' Y' :=
  productDesc (fun _ _ x y => pair (x ≫ f) (y ≫ g))
    (by intros; rw [pair_pre_left, Category.assoc])
    (by intros; rw [pair_pre_right, Category.assoc])

@[reassoc] theorem pair_push (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    pair x y ≫ push f g = pair (x ≫ f) (y ≫ g) := by
  rw [push, pair_productDesc]

theorem push_id (X Y : Ind C) : push (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  apply product_ext
  intros
  rw [pair_push, Category.comp_id, Category.comp_id, Category.comp_id]

theorem push_comp {X'' Y'' : Ind C}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    push f g ≫ push f' g' = push (f ≫ f') (g ≫ g') := by
  apply product_ext
  intros
  rw [pair_push_assoc, pair_push, pair_push, Category.assoc, Category.assoc]

/-- The right variable acts by the pointwise extension itself. -/
theorem push_id_left (X : Ind C) (g : Y ⟶ Y') :
    push (𝟙 X) g = (extend (factors X)).map g := by
  apply product_ext
  intros
  rw [pair_push, Category.comp_id, pair_post_right]

def tensorL (X : Ind C) : Ind C ⥤ Ind C where
  obj := product X
  map g := push (𝟙 X) g
  map_id _ := push_id _ _
  map_comp _ _ := by rw [push_comp, Category.id_comp]

def tensorR (Y : Ind C) : Ind C ⥤ Ind C where
  obj X := product X Y
  map f := push f (𝟙 Y)
  map_id _ := push_id _ _
  map_comp _ _ := by rw [push_comp, Category.id_comp]

instance tensorL_isLeftAdjoint [LeftRigidCategory C] (X : Ind C) :
    (tensorL X).IsLeftAdjoint := by
  let := product_leftAdjoint X
  apply CategoryTheory.Functor.isLeftAdjoint_of_iso (F := extend (factors X))
  exact NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ push _ _
    rw [Category.id_comp, Category.comp_id, push_id_left])

section
variable [BraidedCategory C]

/-- The interchange is determined by its effect on pairs of points. -/
def swap (X Y : Ind C) : product X Y ⟶ product Y X :=
  productDesc (fun A B x y => (J).map (β_ A B).hom ≫ pair y x)
    (by
      intros
      rw [← Functor.map_comp_assoc, braiding_naturality_left, Functor.map_comp, Category.assoc,
        pair_pre_right])
    (by
      intros
      rw [← Functor.map_comp_assoc, braiding_naturality_right, Functor.map_comp, Category.assoc,
        pair_pre_left])

@[reassoc] theorem pair_swap (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair x y ≫ swap X Y = (J).map (β_ A B).hom ≫ pair y x := by
  rw [swap, pair_productDesc]

@[reassoc] theorem swap_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    push f g ≫ swap X' Y' = swap X Y ≫ push g f := by
  apply product_ext
  intros
  rw [pair_push_assoc, pair_swap, pair_swap_assoc, pair_push]

/-- The inverse crossing uses the inverse braiding with arguments reversed. -/
def swapInv (X Y : Ind C) : product X Y ⟶ product Y X :=
  productDesc (fun A B x y => (J).map (β_ B A).inv ≫ pair y x)
    (by
      intros
      rw [← Functor.map_comp_assoc, braiding_inv_naturality_left, Functor.map_comp,
        Category.assoc, pair_pre_right])
    (by
      intros
      rw [← Functor.map_comp_assoc, braiding_inv_naturality_right, Functor.map_comp,
        Category.assoc, pair_pre_left])

@[reassoc] theorem pair_swapInv (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair x y ≫ swapInv X Y = (J).map (β_ B A).inv ≫ pair y x := by
  rw [swapInv, pair_productDesc]

end

theorem swap_swap [SymmetricCategory C] (X Y : Ind C) : swap X Y ≫ swap Y X = 𝟙 _ := by
  apply product_ext
  intros
  rw [pair_swap_assoc, pair_swap, ← Functor.map_comp_assoc, SymmetricCategory.symmetry,
    (J).map_id, Category.id_comp, Category.comp_id]

variable [BraidedCategory C]

def swapIso (X Y : Ind C) : product X Y ≅ product Y X :=
  ⟨swap X Y, swapInv Y X, by
    apply product_ext
    intros
    rw [pair_swap_assoc, pair_swapInv, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      (J).map_id, Category.id_comp, Category.comp_id], by
    apply product_ext
    intros
    rw [pair_swapInv_assoc, pair_swap, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      (J).map_id, Category.id_comp, Category.comp_id]⟩

instance tensorR_isLeftAdjoint [LeftRigidCategory C] (Y : Ind C) :
    (tensorR Y).IsLeftAdjoint :=
  CategoryTheory.Functor.isLeftAdjoint_of_iso
    (show tensorL Y ≅ tensorR Y from NatIso.ofComponents (swapIso Y) (fun f =>
      swap_natural (𝟙 Y) f))

end CatLib.IndTensor
