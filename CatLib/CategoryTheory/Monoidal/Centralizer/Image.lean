/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic

@[expose] public section
/-!
# Double braidings under braided functors

A braided functor carries double braidings to double braidings, so it preserves centralizing
pairs, and a faithful one reflects them.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CatLib

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- The tensorator of a lax braided functor intertwines the two monodromies. -/
@[reassoc] theorem μ_map_doubleBraiding (F : C ⥤ D) [F.LaxBraided] (X Y : C) :
    μ F X Y ≫ F.map (doubleBraiding X Y).hom =
      (doubleBraiding (F.obj X) (F.obj Y)).hom ≫ μ F X Y := by
  simp only [doubleBraiding, Iso.trans_hom, F.map_comp, Category.assoc,
    Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided]

variable (F : C ⥤ D) [F.Braided]

/-- A braided functor carries a double braiding to the conjugate by the tensorator. -/
theorem map_doubleBraiding (X Y : C) :
    F.map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      Functor.OplaxMonoidal.δ F X Y ≫
        ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ μ F X Y := by
  change F.map (doubleBraiding X Y).hom =
    Functor.OplaxMonoidal.δ F X Y ≫ (doubleBraiding (F.obj X) (F.obj Y)).hom ≫ μ F X Y
  rw [← μ_map_doubleBraiding, Functor.Monoidal.δ_μ_assoc]

/-- A braided functor preserves centralizing pairs. -/
theorem Centralizes.map {X Y : C} (h : Centralizes X Y) : Centralizes (F.obj X) (F.obj Y) := by
  have h' := μ_map_doubleBraiding F X Y
  rw [h, F.map_id, Category.comp_id] at h'
  unfold Centralizes
  rw [← cancel_mono (μ F X Y), Category.id_comp]
  exact h'.symm

/-- A faithful braided functor reflects centralizing pairs. -/
theorem Centralizes.of_map [F.Faithful] {X Y : C} (h : Centralizes (F.obj X) (F.obj Y)) :
    Centralizes X Y := by
  have h' := μ_map_doubleBraiding F X Y
  rw [h, Category.id_comp] at h'
  apply F.map_injective
  rw [← cancel_epi (μ F X Y), h']
  simp

end CatLib
