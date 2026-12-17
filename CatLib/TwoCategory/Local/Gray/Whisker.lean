/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:52 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Square

/-! # Whiskering and constraints for action squares

Given an endopseudofunctor F of a bicategory, a square compares
F(f) followed by a target action with a source action followed by f.
The equations below lift the ambient whiskerings and coherence cells
to 2-cells of action squares. The proofs use the compositor and both
unit axioms of F.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B]

namespace Square
variable (F : B ⥤ᵖ B)
    {X Y Z W : B} {x : F.obj X ⟶ X} {y : F.obj Y ⟶ Y} {z : F.obj Z ⟶ Z} {w : F.obj W ⟶ W}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {k : Z ⟶ W}
    (a : F.map f ≫ y ≅ x ≫ f) (b : F.map g ≫ z ≅ y ≫ g) (c : F.map k ≫ w ≅ z ≫ k)

/-- The canonical square on an identity. -/
def unit (x : F.obj X ⟶ X) : F.map (𝟙 X) ≫ x ≅ x ≫ 𝟙 X :=
  whiskerRightIso (F.mapId X) x ≪≫ λ_ x ≪≫ (ρ_ x).symm

/-- Composition of action squares. -/
def chain : F.map (f ≫ g) ≫ z ≅ x ≫ f ≫ g :=
  whiskerRightIso (F.mapComp f g) z ≪≫ stack a b

set_option maxHeartbeats 2000000

/-- Left whiskering of a compatible 2-cell. -/
theorem left (b' : F.map g' ≫ z ≅ y ≫ g') (u : g ⟶ g')
    (d : F.map₂ u ▷ z ≫ b'.hom = b.hom ≫ y ◁ u) :
    F.map₂ (f ◁ u) ▷ z ≫ (chain F a b').hom = (chain F a b).hom ≫ x ◁ f ◁ u := by
  simp only [chain, stack, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_whisker_left, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp f g).hom ▷ z ⊗≫ F.map f ◁ (F.map₂ u ▷ z ≫ b'.hom) ⊗≫
      a.hom ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp f g).hom ▷ z ⊗≫ F.map f ◁ b.hom ⊗≫
      ((F.map f ≫ y) ◁ u ≫ a.hom ▷ g') ⊗≫ 𝟙 _ := by rw [d]; bicategory
    _ = _ := by rw [whisker_exchange a.hom u]; bicategory

/-- Right whiskering of a compatible 2-cell. -/
theorem right (a' : F.map f' ≫ y ≅ x ≫ f') (u : f ⟶ f')
    (d : F.map₂ u ▷ y ≫ a'.hom = a.hom ≫ x ◁ u) :
    F.map₂ (u ▷ g) ▷ z ≫ (chain F a' b).hom = (chain F a b).hom ≫ x ◁ u ▷ g := by
  simp only [chain, stack, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_whisker_right, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp f g).hom ▷ z ⊗≫
      (F.map₂ u ▷ (F.map g ≫ z) ≫ F.map f' ◁ b.hom) ⊗≫ a'.hom ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp f g).hom ▷ z ⊗≫ F.map f ◁ b.hom ⊗≫
      (F.map₂ u ▷ y ≫ a'.hom) ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (F.map₂ u) b.hom]
      bicategory
    _ = _ := by rw [d]; bicategory

/-- Compatibility of the ambient associator. -/
theorem assoc :
    F.map₂ (α_ f g k).hom ▷ w ≫ (chain F a (chain F b c)).hom =
      (chain F (chain F a b) c).hom ≫ x ◁ (α_ f g k).hom := by
  simp only [chain, stack, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_associator, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp (f ≫ g) k).hom ▷ w ⊗≫
        (F.mapComp f g).hom ▷ (F.map k ≫ w) ⊗≫
        (F.map f ◁ ((F.mapComp g k).inv ≫ (F.mapComp g k).hom)) ▷ w ⊗≫
        (F.map f ≫ F.map g) ◁ c.hom ⊗≫ F.map f ◁ b.hom ▷ k ⊗≫ a.hom ▷ g ▷ k ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp (f ≫ g) k).hom ▷ w ⊗≫
        ((F.mapComp f g).hom ▷ (F.map k ≫ w) ≫ (F.map f ≫ F.map g) ◁ c.hom) ⊗≫
        F.map f ◁ b.hom ▷ k ⊗≫ a.hom ▷ g ▷ k ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by rw [← whisker_exchange (F.mapComp f g).hom c.hom]; bicategory

/-- Compatibility of the ambient left unitor. -/
theorem lunit :
    F.map₂ (λ_ f).hom ▷ y ≫ a.hom =
      (chain F (unit F x) a).hom ≫ x ◁ (λ_ f).hom := by
  simp only [chain, stack, unit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_left_unitor]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp (𝟙 X) f).hom ▷ y ⊗≫
      ((F.mapId X).hom ▷ (F.map f ≫ y) ≫ 𝟙 (F.obj X) ◁ a.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange (F.mapId X).hom a.hom]; bicategory

/-- Compatibility of the ambient right unitor. -/
theorem runit :
    F.map₂ (ρ_ f).hom ▷ y ≫ a.hom =
      (chain F a (unit F y)).hom ≫ x ◁ (ρ_ f).hom := by
  simp only [chain, stack, unit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_right_unitor]
  bicategory

end Square
end CatLib.TwoCategory.Gray
