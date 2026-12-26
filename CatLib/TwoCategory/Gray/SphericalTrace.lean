/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.ActionPasting
public import CatLib.TwoCategory.Gray.Spherical.Properties
public import CatLib.TwoCategory.Gray.PlanarTrace

@[expose] public section
/-! # The 2-spherical traces of a spherical 2-category agree on all 2-endomorphisms -/

namespace CategoryTheory.Bicategory.TensorActions.Pivotal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : TensorActions B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The back 2-spherical trace of a 2-endomorphism `α` of a 1-morphism with target `X` is the
back 2-spherical trace of the right planar trace of `α`, a 2-endomorphism of the identity
of `X`. -/
theorem backTrace_rightTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    V.backTrace (P.rightTrace α) = V.backTrace α :=
  P.rightTrace_tensorRight_whiskerRight (V.dualObj X) α (V.ev X)

/-- The front 2-spherical trace of a 2-endomorphism `α` of a 1-morphism with target `X` is
the front 2-spherical trace of the right planar trace of `α`, a 2-endomorphism of the identity
of `X`. -/
theorem frontTrace_rightTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace (P.rightTrace α) = V.frontTrace α :=
  P.rightTrace_tensorLeft_whiskerRight (V.dualObj X) α (V.evDual X)

/-- In a spherical 2-category the front and the back 2-spherical trace of a 2-endomorphism of
any 1-morphism are equal. -/
theorem IsSpherical.frontTrace_eq_backTrace (hS : V.IsSpherical) {A X : B} {f : A ⟶ X}
    (α : f ⟶ f) : V.frontTrace α = V.backTrace α := by
  rw [← V.frontTrace_rightTrace α, ← V.backTrace_rightTrace α]
  exact hS X _

end CategoryTheory.Bicategory.TensorActions.Pivotal
