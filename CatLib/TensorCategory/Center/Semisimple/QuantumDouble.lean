/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Semisimple.Basic
public import CatLib.TensorCategory.ReverseBraided

@[expose] public section
/-! # From a braided category and its reverse to the Drinfeld centre -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace DrinfeldCenter

/-- The reverse of a braided category inside the centre, each object taking its braiding in the
reverse category, the inverse of that of `C`, as half-braiding: the centre of the reverse category
is that of `C`, as the two have one monoidal structure. -/
noncomputable def ofBraidedInv : C ⥤ DrinfeldCenter C :=
  @Center.ofBraided C _ _ (reverseBraidedCategory C)

noncomputable instance : (ofBraidedInv C).Monoidal :=
  inferInstanceAs (@Center.ofBraided C _ _ (reverseBraidedCategory C)).Monoidal

end DrinfeldCenter

end CatLib.FusionCategory
