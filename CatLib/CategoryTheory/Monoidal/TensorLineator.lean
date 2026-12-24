/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:54:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterSupported

/-!
# Lineators of left tensoring

Passing `A` through `Z` supplies a left module comparison for `Z ⊗ -`.
Rebracketing detects its naturality and tensor condition by right
whiskering. The other module structure is the associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLineator
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A B Z W X Y : C}

/-- Change brackets on a comparison, retaining the rightmost factor. -/
def move (d : A ⊗ Z ⟶ Z ⊗ B) (X : C) : A ⊗ (Z ⊗ X) ⟶ Z ⊗ (B ⊗ X) :=
  (α_ A Z X).inv ≫ d ▷ X ≫ (α_ Z B X).hom

/-- The corresponding isomorphism. -/
def moveIso (d : A ⊗ Z ≅ Z ⊗ B) (X : C) : A ⊗ (Z ⊗ X) ≅ Z ⊗ (B ⊗ X) :=
  (α_ A Z X).symm ≪≫ (tensorRight X).mapIso d ≪≫ α_ Z B X

@[simp] theorem moveIso_hom (d : A ⊗ Z ≅ Z ⊗ B) (X : C) :
    (moveIso d X).hom = move d.hom X := rfl

@[reassoc] theorem move_natural (d : A ⊗ Z ⟶ Z ⊗ B) (f : X ⟶ Y) :
    A ◁ Z ◁ f ≫ move d Y = move d X ≫ Z ◁ B ◁ f := by
  unfold move
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right, Category.assoc, Category.assoc]

theorem move_interchange (d : A ⊗ Z ⟶ Z ⊗ B) (X Y : C) :
    (α_ A (Z ⊗ X) Y).inv ≫ move d X ▷ Y ≫ (α_ Z (B ⊗ X) Y).hom =
      A ◁ (α_ Z X Y).hom ≫ move d (X ⊗ Y) ≫ Z ◁ (α_ B X Y).inv := by
  unfold move
  monoidal

theorem move_natural_iff (d : A ⊗ Z ⟶ Z ⊗ A) (e : B ⊗ W ⟶ W ⊗ B)
    (f : A ⟶ B) (p : Z ⟶ W) (X : C) :
    (f ⊗ₘ p ▷ X) ≫ move e X = move d X ≫ (p ⊗ₘ f ▷ X) ↔
      ((f ⊗ₘ p) ≫ e) ▷ X = (d ≫ (p ⊗ₘ f)) ▷ X := by
  unfold move
  have l := associator_inv_naturality f p (𝟙 X)
  have r := associator_naturality p f (𝟙 X)
  simp only [tensorHom_id] at l r
  rw [reassoc_of% l, Category.assoc, Category.assoc, ← r, cancel_epi, ← Category.assoc, ← Category.assoc,
    cancel_mono, comp_whiskerRight, comp_whiskerRight]

theorem move_left_iff (d : A ⊗ Z ⟶ Z ⊗ A) (e : B ⊗ Z ⟶ Z ⊗ B)
    (f : A ⟶ B) (X : C) :
    f ▷ (Z ⊗ X) ≫ move e X = move d X ≫ Z ◁ f ▷ X ↔
      (f ▷ Z ≫ e) ▷ X = (d ≫ Z ◁ f) ▷ X := by
  simpa only [id_tensorHom, tensorHom_id, id_whiskerRight] using move_natural_iff d e f (𝟙 Z) X

theorem move_middle_iff (d : A ⊗ Z ⟶ Z ⊗ A) (e : A ⊗ W ⟶ W ⊗ A)
    (p : Z ⟶ W) (X : C) :
    A ◁ p ▷ X ≫ move e X = move d X ≫ p ▷ (A ⊗ X) ↔
      (A ◁ p ≫ e) ▷ X = (d ≫ p ▷ A) ▷ X := by
  simpa only [id_tensorHom, tensorHom_id, id_whiskerRight] using move_natural_iff d e (𝟙 A) p X

/-- Crossing past a product of two acting objects. -/
def product (d : A ⊗ Z ⟶ Z ⊗ A) (e : B ⊗ Z ⟶ Z ⊗ B) : (A ⊗ B) ⊗ Z ⟶ Z ⊗ (A ⊗ B) :=
  (α_ A B Z).hom ≫ A ◁ e ≫ (α_ A Z B).inv ≫ d ▷ B ≫ (α_ Z A B).hom

theorem move_product (d : A ⊗ Z ⟶ Z ⊗ A) (e : B ⊗ Z ⟶ Z ⊗ B) (X : C) :
    move (product d e) X ≫ Z ◁ (α_ A B X).hom =
      (α_ A B (Z ⊗ X)).hom ≫ A ◁ move e X ≫ move d (B ⊗ X) := by
  unfold move product
  monoidal

theorem move_tensor_iff (d : A ⊗ Z ⟶ Z ⊗ A) (e : B ⊗ Z ⟶ Z ⊗ B)
    (u : (A ⊗ B) ⊗ Z ⟶ Z ⊗ (A ⊗ B)) (X : C) :
    move u X ≫ Z ◁ (α_ A B X).hom =
      (α_ A B (Z ⊗ X)).hom ≫ A ◁ move e X ≫ move d (B ⊗ X) ↔
    u ▷ X = product d e ▷ X := by
  rw [← move_product, cancel_mono, move, move, cancel_epi, cancel_mono]

/-- Move the ambient associators back to the source and target sides. -/
def unmove (p : A ⊗ (Z ⊗ X) ≅ Z ⊗ (B ⊗ X)) : (A ⊗ Z) ⊗ X ≅ (Z ⊗ B) ⊗ X :=
  α_ A Z X ≪≫ p ≪≫ (α_ Z B X).symm

theorem unmove_iff (p : A ⊗ (Z ⊗ X) ≅ Z ⊗ (B ⊗ X)) (f : A ⊗ Z ⟶ Z ⊗ B) :
    (unmove p).hom = f ▷ X ↔ p.hom = move f X := by
  simp only [unmove, move, Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]

theorem unmove_interchange (p : A ⊗ (Z ⊗ X) ≅ Z ⊗ (B ⊗ X))
    (q : A ⊗ (Z ⊗ (X ⊗ Y)) ≅ Z ⊗ (B ⊗ (X ⊗ Y)))
    (h : (α_ A (Z ⊗ X) Y).inv ≫ p.hom ▷ Y ≫ (α_ Z (B ⊗ X) Y).hom =
      A ◁ (α_ Z X Y).hom ≫ q.hom ≫ Z ◁ (α_ B X Y).inv) :
    (unmove q).hom =
      (α_ _ _ _).inv ≫ (unmove p).hom ▷ Y ≫ (α_ _ _ _).hom := by
  have r : q.hom = A ◁ (α_ Z X Y).inv ≫ (α_ A (Z ⊗ X) Y).inv ≫ p.hom ▷ Y ≫
      (α_ Z (B ⊗ X) Y).hom ≫ Z ◁ (α_ B X Y).hom := by
    rw [← Category.assoc (p.hom ▷ Y), ← Category.assoc (α_ A (Z ⊗ X) Y).inv, h]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id,
      ← whiskerLeft_comp_assoc, Category.id_comp]
  simp only [unmove, Iso.trans_hom, Iso.symm_hom, r]
  monoidal

/-- The relative center hexagon in the direction of a left lineator. -/
theorem inverse_hexagon_iff (d : A ⊗ Z ≅ Z ⊗ A) (e : B ⊗ Z ≅ Z ⊗ B)
    (u : (A ⊗ B) ⊗ Z ≅ Z ⊗ (A ⊗ B)) :
    u.hom = product d.hom e.hom ↔
      u.inv = (α_ Z A B).inv ≫ d.inv ▷ B ≫ (α_ A Z B).hom ≫ A ◁ e.inv ≫ (α_ A B Z).inv := by
  let t := α_ A B Z ≪≫ (tensorLeft A).mapIso e ≪≫ (α_ A Z B).symm ≪≫
    (tensorRight B).mapIso d ≪≫ α_ Z A B
  change u.hom = t.hom ↔ u.inv = (_ ≫ _ ≫ _ ≫ _ ≫ _)
  have i : t.inv = (α_ Z A B).inv ≫ d.inv ▷ B ≫ (α_ A Z B).hom ≫ A ◁ e.inv ≫ (α_ A B Z).inv := by
    simp only [t, Iso.trans_inv, Iso.symm_inv, Category.assoc]
    rfl
  rw [← i]
  exact ⟨fun h => congrArg Iso.inv (Iso.ext h),
    fun h => congrArg Iso.inv (Iso.ext (show u.symm.hom = t.symm.hom from h))⟩

theorem unmove_natural (p : A ⊗ (Z ⊗ X) ≅ Z ⊗ (B ⊗ X))
    (q : A ⊗ (Z ⊗ Y) ≅ Z ⊗ (B ⊗ Y)) (f : X ⟶ Y)
    (h : A ◁ Z ◁ f ≫ q.hom = p.hom ≫ Z ◁ B ◁ f) :
    (A ⊗ Z) ◁ f ≫ (unmove q).hom = (unmove p).hom ≫ (Z ⊗ B) ◁ f := by
  simp only [unmove, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [associator_naturality_right_assoc, reassoc_of% h, associator_inv_naturality_right]

end CatLib.TensorLineator
