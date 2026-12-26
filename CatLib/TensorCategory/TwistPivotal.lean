/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TwistedPairing.Properties

@[expose] public section
/-!
# The pivotal structure of a twist

In a braided monoidal category with duals, every natural isomorphism `ψ_X : X ≅ X^**` has the
form `ψ_X = u_X ∘ θ_X` for an automorphism `θ` of the identity functor, where `u` is the
Drinfeld morphism, and `ψ` is a pivotal structure exactly when `θ` is a twist.
`CatLib.TensorCategory.twistPivotal θ h` is the pivotal structure of a twist `θ`. It is a definition, not
an instance: a braided category has many twists. For a ribbon structure it is spherical, and
its traces are the traces `CatLib.TensorCategory.ribbonTrace θ`.
-/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The pivotal structure `ψ = u ∘ θ` of a twist `θ` on a braided monoidal category with
duals: the pivotal isomorphism of `X` is `θ_X : X ≅ X` followed by the Drinfeld morphism
`u_X : X ≅ X^**`.

See more: egno-tensor-categories p.234
See more: egno-tensor-categories p.235
Convention: duals are Mathlib's right duals (EGNO's left duals), and the structure is defined for twists only, the balancing axiom being what makes `u ∘ θ` compatible with the tensor product; a ribbon structure `θ` is in particular a twist. -/
@[instance_reducible]
def twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) : PivotalStructure C :=
  (BraidingTwist.mk θ h).toPivotal

end CatLib.TensorCategory
