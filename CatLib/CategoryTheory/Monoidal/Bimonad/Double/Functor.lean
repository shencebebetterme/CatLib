/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:36:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal

/-! # Functoriality of the relative centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]

namespace Relative
variable {U : D ⥤ C} (P : Relative U) {X Y Z : C}

def pre (p : Family (U ⋙ tensorLeft Y) U Z) (f : X ⟶ Y) :
    Family (U ⋙ tensorLeft X) U Z where
  app M := f ▷ U.obj M ≫ p.app M
  naturality M N g := by
    change X ◁ U.map g ≫ f ▷ U.obj N ≫ p.app N = (_ ≫ _) ≫ U.map g ▷ Z
    rw [whisker_exchange_assoc,assoc]
    exact congrArg (f ▷ U.obj M ≫ ·) (p.naturality g)

def map (f : X ⟶ Y) : (P X).obj ⟶ (P Y).obj := (P X).desc (pre (P Y).part f)

@[reassoc]
theorem natural (f : X ⟶ Y) (M : D) :
    (P X).part.app M ≫ U.obj M ◁ P.map f = f ▷ U.obj M ≫ (P Y).part.app M :=
  (P X).fac _ M

theorem map_id (X : C) : P.map (𝟙 X) = 𝟙 _ := by
  apply (P X).hom_ext
  intro M
  rw [P.natural]
  simp

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : P.map (f ≫ g) = P.map f ≫ P.map g := by
  apply (P X).hom_ext
  intro M
  rw [P.natural,comp_whiskerRight,whiskerLeft_comp,P.natural_assoc,P.natural,assoc]

def functor : C ⥤ C where
  obj X := (P X).obj
  map := P.map
  map_id := P.map_id
  map_comp := P.map_comp

end Relative
end CatLib.HopfDouble
