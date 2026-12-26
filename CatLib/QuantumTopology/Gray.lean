/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:15:44 +08:00
-/
module

public import Canon.CategoryTheory.Bicategory.Semistrict.Basic
public import CatLib.TwoCategory.Gray.ExchangeLaws
public import CatLib.TwoCategory.Gray.ExchangeTensor

/-! # From cubical tensor pseudofunctors to the Douglas–Reutter conventions

All tensor actions come from the given Gray monoid. The interchanger in
the partial tensor presentation starts with the second factor, hence is
the inverse of CatLib's interchanger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
variable {B D : Type*} [Bicategory B] [Bicategory D]
    (F : StrictPseudofunctor B D) {X Y Z : B}

theorem map_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    F.map₂ (f ◁ β) = eqToHom (F.map_comp f g) ≫
      (F.map f ◁ F.map₂ β) ≫ eqToHom (F.map_comp f g').symm := by
  rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  rfl

theorem map_whiskerRight {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    F.map₂ (α ▷ g) = eqToHom (F.map_comp f g) ≫
      (F.map₂ α ▷ F.map g) ≫ eqToHom (F.map_comp f' g).symm := by
  rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  rfl

end

namespace MonoidStructure
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)

/-- The semistrict tensor structure used by the four-dimensional state sum.
No extra coherence witnesses are required. -/
def semistrict : SemistrictMonoidal B where
  tensorObj := G.obj
  tensorUnit := G.unit
  tensorLeft A := G.leftAction A _ _
  tensorRight A := G.rightAction A _ _
  tensorLeft_id := G.map_id_id
  tensorRight_id A X := G.map_id_id X A
  tensorLeft_comp A {_ _ _} f g := G.L_comp A f g
  tensorRight_comp A {_ _ _} f g := G.R_comp f g A
  tensorLeft_whiskerLeft A {_ _ _} f {_ _} β := map_whiskerLeft (G.tensoringLeft A) f β
  tensorLeft_whiskerRight A {_ _ _} {_ _} α g := map_whiskerRight (G.tensoringLeft A) α g
  tensorRight_whiskerLeft A {_ _ _} f {_ _} β := map_whiskerLeft (G.tensoringRight A) f β
  tensorRight_whiskerRight A {_ _ _} {_ _} α g := map_whiskerRight (G.tensoringRight A) α g
  tensorObj_unit_left := G.left_obj
  tensorObj_unit_right := G.right_obj
  tensorObj_assoc := G.assoc_obj
  tensorLeft_unit := G.leftAction_unit
  tensorRight_unit := G.rightAction_unit
  tensorLeft_tensorLeft := G.leftAction_leftAction
  tensorRight_tensorRight := G.rightAction_rightAction
  tensorLeft_tensorRight := G.leftAction_rightAction
  interchange f g := (G.interchanger f g).symm
  interchange_id_left A {_ _} g := G.interchanger_id_left A g
  interchange_id_right := G.interchanger_id_right
  interchange_comp_left f f' g := G.interchanger_comp_left f f' g
  interchange_comp_right f g g' := G.interchanger_comp_right f g g'
  interchange_naturality_left α g := G.interchanger_naturality_left α g
  interchange_naturality_right {_ _ _ _} f {_ _} β := G.interchanger_naturality_right f β
  interchange_tensorLeft A {_ _ _ _} f g := G.interchanger_tensorLeft A f g
  interchange_tensorRight_tensorLeft X {_ _ _ _} f g := G.interchanger_tensorRight_tensorLeft X f g
  interchange_tensorRight Y {_ _ _ _} f g := G.interchanger_tensorRight Y f g

@[simp] theorem semistrict_interchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.semistrict.interchange f g = (G.interchanger f g).symm := rfl

end MonoidStructure
end CatLib.TwoCategory.Gray
