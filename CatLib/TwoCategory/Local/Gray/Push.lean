/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:53:11 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Square

/-! # Transport of commuting squares by pseudofunctors

The image of a square includes the two compositors of the
pseudofunctor. When two squares stack, the extra compositors at the
outer vertical edges are exactly the change of boundary.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B]

namespace Square
variable {D : Type*} [Bicategory D] (F : B ⥤ᵖ D)
    {U V U' V' U'' V'' : B}
    {f a : U ⟶ U'} {g d : V ⟶ V'} {f' : U' ⟶ U''} {g' : V' ⟶ V''}
    {p : U ⟶ V} {p' : U' ⟶ V'} {p'' : U'' ⟶ V''}
    (u : f ≫ p' ≅ p ≫ g) (v : f' ≫ p'' ≅ p' ≫ g')

/-- Apply a pseudofunctor to a square, splitting both composites. -/
def push : F.map f ≫ F.map p' ≅ F.map p ≫ F.map g :=
  (F.mapComp f p').symm ≪≫ F.map₂Iso u ≪≫ F.mapComp p g

theorem push_change (i : a ≅ f) (j : d ≅ g) :
    push F (change u i j) = change (push F u) (F.map₂Iso i) (F.map₂Iso j) := by
  apply Iso.ext
  simp only [push, change, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem map_assoc_inv {W X Y Z : B} (l : W ⟶ X) (m : X ⟶ Y) (n : Y ⟶ Z) :
    F.map₂ (α_ l m n).inv = (F.mapComp l (m ≫ n)).hom ≫
      F.map l ◁ (F.mapComp m n).hom ≫ (α_ (F.map l) (F.map m) (F.map n)).inv ≫
      (F.mapComp l m).inv ▷ F.map n ≫ (F.mapComp (l ≫ m) n).inv := by
  apply (cancel_epi (F.map₂ (α_ l m n).hom)).mp
  rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id, F.map₂_associator]
  simp

/-- Compatibility with stacking, including nontrivial compositors. -/
theorem push_stack :
    push F (stack u v) = change (stack (push F u) (push F v))
      (F.mapComp f f') (F.mapComp g g') := by
  apply Iso.ext
  simp only [push, stack, change, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, F.map₂_comp, F.map₂_associator,
    map_assoc_inv, F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, comp_whiskerRight, whiskerLeft_comp]

theorem change_twice {a' : U ⟶ U'} {d' : V ⟶ V'}
    (i : a ≅ f) (j : d ≅ g) (i' : a' ≅ a) (j' : d' ≅ d) :
    change (change u i j) i' j' = change u (i' ≪≫ i) (j' ≪≫ j) := by
  apply Iso.ext
  simp only [change, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]

theorem change_refl : change u (Iso.refl _) (Iso.refl _) = u := by
  apply Iso.ext
  simp [change]

/-- Stacking with arbitrary changes of boundary commutes with pushforward. -/
theorem push_stack_change {s : U ⟶ U''} {t : V ⟶ V''}
    (i : s ≅ f ≫ f') (j : t ≅ g ≫ g') :
    push F (change (stack u v) i j) = change (stack (push F u) (push F v))
      (F.map₂Iso i ≪≫ F.mapComp f f') (F.map₂Iso j ≪≫ F.mapComp g g') := by
  rw [push_change, push_stack, change_twice]

end Square
end CatLib.TwoCategory.Gray
