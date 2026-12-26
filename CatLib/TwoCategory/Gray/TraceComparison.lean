/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.CategoryTheory.Bicategory.Pivotal
public import CatLib.TwoCategory.Gray.TensorActions

@[expose] public section
/-! # Planar traces of tensor products in the two forms of a monoidal 2-category -/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorActions

variable {B : Type u} [Bicategory.{w, v} B]

/-- The right planar traces of heterogeneously equal 2-endomorphisms are heterogeneously
equal. -/
theorem rightTrace_heq (P : Bicategory.PlanarPivotal B) {a b a' b' : B} {f : a ⟶ b}
    {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (hf : HEq f f') {α : f ⟶ f} {α' : f' ⟶ f'}
    (hα : HEq α α') : HEq (P.rightTrace α) (P.rightTrace α') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hα
  rfl

end CategoryTheory.Bicategory.TensorActions
