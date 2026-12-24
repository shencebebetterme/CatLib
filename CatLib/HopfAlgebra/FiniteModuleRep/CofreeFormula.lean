/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:07:32 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.CofreeAdjunction

/-! # The explicit adjunction formula of GHS Lemma 4.12
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
local notation "U" => forgetFinite k H

variable (X : FiniteModuleRep k H) (V : FGModuleCat.{u} k)

/-- The adjunction sends a linear map to its translates. -/
theorem cofreeAdjunction_apply (f : (U).obj X ⟶ V) (x : X.V) (h : H) :
    (show H →ₗ[k] V from (((cofreeAdjunction k H).2.homEquiv X V) f).hom.hom x) h =
      f.hom.hom (X.ρ h x) := by
  suffices ((cofreeAdjunction k H).2.homEquiv X V) f = coinducedEquiv k H X V f by
    rw [this]
    rfl
  apply ((cofreeAdjunction k H).2.homEquiv X V).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact ((coinducedEquiv k H X V).symm_apply_apply f).symm

/-- The inverse evaluates at the unit of the algebra. -/
theorem cofreeAdjunction_symm (g : X ⟶ (cofreeAdjunction k H).1.obj V) (x : X.V) :
    (((cofreeAdjunction k H).2.homEquiv X V).symm g).hom.hom x =
      (show H →ₗ[k] V from g.hom.hom x) 1 := rfl

end CatLib.FiniteModuleRep
