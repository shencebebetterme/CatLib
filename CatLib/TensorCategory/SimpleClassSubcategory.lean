/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The fusion subcategory spanned by a set of classes of simple objects closed under fusion.
-/
public import CatLib.TensorCategory.FusionSubcategory

@[expose] public section
open CatLib
/-! # The fusion subcategory of a set of classes of simple objects -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace CatLib.TensorCategory

section Def

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The objects all of whose simple constituents have their class in `S`: every class of
simple objects whose chosen representative has a non-zero morphism to the object belongs to
`S`. -/
def ofSimpleClasses (S : Set (SimpleClass C)) : ObjectProperty C :=
  fun Z => ∀ a : SimpleClass C, (∃ f : a.rep ⟶ Z, f ≠ 0) → a ∈ S

end Def

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

end CatLib.TensorCategory
