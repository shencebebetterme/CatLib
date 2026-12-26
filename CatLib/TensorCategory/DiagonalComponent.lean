/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The diagonal component categories of a monoidal category, with the components of the unit
object as their unit objects.
-/
public import CatLib.CategoryTheory.EpiMonoIdempotent
public import CatLib.TensorCategory.Component.Laws
public import CatLib.TensorCategory.UnitComponent
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section
/-! # The diagonal component categories `C_ii` -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

namespace UnitComponent

/-- A component `𝟙_i` of the unit object is a direct summand of the unit object: its inclusion
followed by its projection is the identity of `𝟙_i`. -/
def retract (c : UnitComponent C) : Retract c.obj (𝟙_ C) where
  i := c.ι
  r := c.π
  retract :=
    have := c.epi_π
    have := c.mono_ι
    comp_eq_id_of_epi_of_mono_of_idem c.π c.ι (by rw [c.π_comp_ι, c.idem_comp_idem])

end UnitComponent

end CatLib.TensorCategory
