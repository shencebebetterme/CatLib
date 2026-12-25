/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:59:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Diagram
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Applying a monoidal functor to all intervals

The transported multiplication is the tensorator followed by the image of
multiplication. No exactness or assumption on duals is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

namespace Diagram
open Functor.LaxMonoidal Functor.Monoidal
variable (F : C ⥤ D) [F.Monoidal]

/-- The image of a tensor diagram. -/
def image (X : Diagram C I) : Diagram D I where
  edge a := F.obj (X.edge a)
  unit i := εIso F ≪≫ F.mapIso (X.unit i)
  mul a b := μIso F _ _ ≪≫ F.mapIso (X.mul a b)
  left a := by
    simp only [Iso.trans_hom, εIso_hom, μIso_hom, CategoryTheory.Functor.mapIso_hom,
      comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, X.left,
      ← left_unitality]
  right a := by
    simp only [Iso.trans_hom, εIso_hom, μIso_hom, CategoryTheory.Functor.mapIso_hom,
      whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp, X.right,
      ← right_unitality]
  assoc a b c := by
    simp only [Iso.trans_hom, μIso_hom, CategoryTheory.Functor.mapIso_hom, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc, μ_natural_left_assoc, μ_natural_right_assoc,
      ← F.map_comp, X.assoc]
    rw [F.map_comp, associativity_assoc]

/-- Functoriality on interval morphisms. -/
def map (I : Type*) [Preorder I] : Diagram C I ⥤ Diagram D I where
  obj X := image F X
  map f := {
    app a := F.map (f.app a)
    unit i := by
      simp only [image, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc,
        ← F.map_comp, f.unit]
    mul a b := by
      simp only [image, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, μIso_hom,
        Category.assoc, μ_natural_assoc, ← F.map_comp, f.mul] }
  map_id _ := Hom.ext (by funext _ _ _; apply F.map_id)
  map_comp _ _ := Hom.ext (by funext _ _ _; apply F.map_comp)

theorem image_restrict (X : Diagram C J) (f : I →o J) :
    image F (X.restrict f) = (image F X).restrict f := rfl

end Diagram

end CatLib.TensorNerve
