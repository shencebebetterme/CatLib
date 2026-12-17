/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:06:06 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Whisker
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Pseudonaturality squares preserve adjunctions by mates

A naturality square for the unit of an adjunction forces the
comparison on the right adjoint to be the mate of the inverse
comparison on the left adjoint. The mate equivalence then detects
compatibility of any two 2-cells on the horizontal edges.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B]

namespace Square
variable (F : B ⥤ᵖ B)
    {X Y : B} {x x' : F.obj X ⟶ X} {y y' : F.obj Y ⟶ Y}
    {f : X ⟶ Y} {g : Y ⟶ X} (d : Bicategory.Adjunction f g)
    (a : F.map f ≫ y ≅ x ≫ f) (c : F.map g ≫ x ≅ y ≫ g)

set_option maxHeartbeats 1800000

/-- The unit naturality equation determines the square on the right adjoint. -/
theorem mate_of_unit
    (e : F.map₂ d.unit ▷ x ≫ (chain F a c).hom = (unit F x).hom ≫ x ◁ d.unit) :
    mateEquiv (F.mapAdjunction d) d a.inv = c.hom := by
  rw [mateEquiv_eq_iff, Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply]
  simp only [Pseudofunctor.mapAdjunction_unit, comp_whiskerRight, Category.assoc]
  simp only [chain, stack, unit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at e
  rw [← cancel_mono ((α_ (F.map f) y g).inv ≫ a.hom ▷ g ≫ (α_ x f g).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [e]
  simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- Whiskering a left square at its source is whiskering its mate there. -/
theorem mate_source (t : x ⟶ x') (p : x' ≫ f ⟶ F.map f ≫ y) :
    mateEquiv (F.mapAdjunction d) d (t ▷ f ≫ p) =
      F.map g ◁ t ≫ mateEquiv (F.mapAdjunction d) d p := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ F.map g ◁ (x ◁ d.unit ≫ t ▷ (f ≫ g)) ⊗≫
      F.map g ◁ p ▷ g ⊗≫ (F.mapAdjunction d).counit ▷ y ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange t d.unit]; bicategory

/-- Whiskering at the target is likewise natural in mates. -/
theorem mate_target (t : y ⟶ y') (p : x ≫ f ⟶ F.map f ≫ y) :
    mateEquiv (F.mapAdjunction d) d (p ≫ F.map f ◁ t) =
      mateEquiv (F.mapAdjunction d) d p ≫ t ▷ g := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ F.map g ◁ x ◁ d.unit ⊗≫ F.map g ◁ p ▷ g ⊗≫
        ((F.map g ≫ F.map f) ◁ t ≫ (F.mapAdjunction d).counit ▷ y') ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [whisker_exchange (F.mapAdjunction d).counit t]; bicategory

/-- A square of 2-cells commutes on the left adjoint if and only if
it commutes on the right adjoint. -/
theorem mate_iff (a' : F.map f ≫ y' ≅ x' ≫ f) (c' : F.map g ≫ x' ≅ y' ≫ g)
    (u : x ≅ x') (v : y ≅ y')
    (h : mateEquiv (F.mapAdjunction d) d a.inv = c.hom)
    (k : mateEquiv (F.mapAdjunction d) d a'.inv = c'.hom) :
    a ≪≫ whiskerRightIso u f = whiskerLeftIso (F.map f) v ≪≫ a' ↔
      c ≪≫ whiskerRightIso v g = whiskerLeftIso (F.map g) u ≪≫ c' := by
  rw [Iso.ext_iff, Iso.ext_iff]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq,
    ← (mateEquiv (F.mapAdjunction d) d).injective.eq_iff, mate_source, mate_target, h, k,
    eq_comm]

end Square
end CatLib.TwoCategory.Gray
