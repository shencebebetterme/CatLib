/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:28:33 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Fiber
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory
public import CatLib.TensorCategory.Reconstruction.Bialgebra
public import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# Recovery of a finite-dimensional bialgebra (EGNO Theorem 5.2.3)

In the representation category, the action of the bialgebra on the unit
is its counit, and its action on a tensor product is induced by its coproduct.
These two formulas identify the coalgebra structure reconstructed from the
forgetful functor with the original one under the regular-module isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory
open scoped TensorProduct

universe u
variable (k A : Type u) [Field k] [Ring A] [Bialgebra k A] [FiniteDimensional k A]

/-- Evaluation at the unit representation recovers the counit. -/
@[simp] theorem counit_endAlgEquiv (a : A) :
    FiberEnd.counit k (forget k A) (endAlgEquiv k A a) = Coalgebra.counit (R := k) a := by
  change (unit k A).ρ a (1 : k) = _
  rw [unit_ρ_apply, mul_one]

/-- The action on every pure tensor recovers the coproduct. -/
theorem comul_endAlgEquiv (a : A) :
    FiberEnd.comul k (forget k A) (endAlgEquiv k A a) =
      TensorProduct.map (endAlgEquiv k A).toLinearMap (endAlgEquiv k A).toLinearMap
        (Coalgebra.comul (R := k) a) := by
  refine FiberEnd.tensor₂_ext k (forget k A) fun X Y x y => ?_
  rw [FiberEnd.comul_apply, TensorProduct.map_map]
  exact tensor_ρ_apply_tmul X Y a x y

attribute [local instance] FiberEnd.bialgebra

/-- EGNO 5.2.3, the algebra-to-representations-to-algebra direction. The
canonical equivalence preserves both the product and the coproduct. -/
def endBialgEquiv : A ≃ₐc[k] End (forget k A) :=
  BialgEquiv.ofAlgEquiv (endAlgEquiv k A)
    (AlgHom.ext (counit_endAlgEquiv k A))
    (AlgHom.ext fun a => (comul_endAlgEquiv k A a).symm)

/-- The recovered element acts on every object by the original representation. -/
@[simp] theorem endBialgEquiv_apply (a : A) (X : FiniteModuleRep k A) (x : X.V) :
    ((endBialgEquiv k A a).asHom.app X).hom x = X.ρ a x := rfl

end CatLib.FiniteModuleRep
