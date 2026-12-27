/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Classification.Superspace

@[expose] public section
open CatLib.SuperVectorSpaces (ParityGroup)
/-!
# Powers of an involution

## Main results

* `CatLib.TwoCategory.IdInvolution.pow_odd`: the element of `ℤ/2` that is not neutral acts by the
  involution.
* `CatLib.TwoCategory.IdInvolution.pow_comp_pow`: the action of a product.
-/

universe u v w

open CategoryTheory

namespace CatLib.TwoCategory

namespace IdInvolution

variable {C : Type w} [Category.{v} C] (θ : IdInvolution C)

/-- The element that is not neutral acts by the involution. -/
theorem pow_odd (X : C) : θ.pow CatLib.SuperVectorSpaces.generator X = θ.app X :=
  ite_eq_right CatLib.SuperVectorSpaces.generator_ne_one

/-- The action of a product. -/
theorem pow_comp_pow (z z' : ParityGroup.{max w v}) (X : C) :
    θ.pow z X ≫ θ.pow z' X = θ.pow (z * z') X := by
  rw [mul_comm, θ.pow_mul]

end IdInvolution

end CatLib.TwoCategory
