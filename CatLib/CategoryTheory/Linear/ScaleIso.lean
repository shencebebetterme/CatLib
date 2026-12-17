/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:14:23 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic

/-! # Unit scalars on isomorphisms in a linear category -/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- Rescale an isomorphism by a unit s. Its inverse is rescaled by s⁻¹. -/
def scaleIsoByUnit {k C : Type*} [CommRing k] [Category* C] [Preadditive C] [Linear k C]
    {X Y : C} (s : kˣ) (q : X ≅ Y) : X ≅ Y where
  hom := (s : k) • q.hom
  inv := (↑s⁻¹ : k) • q.inv
  hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
  inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]

end CatLib
