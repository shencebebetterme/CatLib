/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:03:55 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod

/-! # Changing the underlying object of a bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory Category MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {A B : Mon C} (M : Bimod A B) {Y : C} (e : M.X ≅ Y)

/-- Transport both actions along a single isomorphism in the ambient category. -/
@[simps]
def ofIso : Bimod A B where
  X := Y
  actLeft := A.X ◁ e.inv ≫ M.actLeft ≫ e.hom
  actRight := e.inv ▷ B.X ≫ M.actRight ≫ e.hom
  one_actLeft := by rw [← whisker_exchange_assoc]; simp
  actRight_one := by rw [whisker_exchange_assoc]; simp
  left_assoc := by rw [← whisker_exchange_assoc]; simp
  right_assoc := by rw [whisker_exchange_assoc]; simp
  middle_assoc := by simp

/-- The original isomorphism intertwines both transported actions. -/
@[simps!]
def isoOfChange : M ≅ ofIso M e :=
  Bimod.isoOfIso e
    (by dsimp only [ofIso]; rw [← assoc (A.X ◁ e.hom),← whiskerLeft_comp,e.hom_inv_id,whiskerLeft_id,id_comp])
    (by dsimp only [ofIso]; rw [← assoc (e.hom ▷ B.X),← comp_whiskerRight,e.hom_inv_id,id_whiskerRight,id_comp])

end CatLib.Bimodule
