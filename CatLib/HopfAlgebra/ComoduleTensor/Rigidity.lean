/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:59:13 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.BidualCoevaluation
public import CatLib.HopfAlgebra.ComoduleTensor.InverseDual
public import CatLib.HopfAlgebra.ComoduleTensor.Duality
public import CatLib.HopfAlgebra.ComoduleTensor.RingCategory
public import CatLib.TensorCategory.Basic

/-! # Rigidity of finite-dimensional right comodules (EGNO 5.3.8 and 5.4.1(3))

The dual twisted by the inverse antipode pairs with the original comodule
by transport along the canonical bidual isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory MonoidalCategory
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (h : HasBijectiveAntipode k H) (X : FiniteRightComodule k H)

/-- The right pairing in EGNO's convention, obtained from the left pairing
for the inverse-antipode dual. -/
@[instance_reducible] def inverseExactPairing : ExactPairing (inverseDual h X) X :=
  exactPairingCongrRight (bidualIso h X)

/-- Under the fiber identifications, the cap applies the functional to the vector. -/
theorem inverseEvaluation_apply (x : X.obj) (φ : (inverseDual h X).obj) :
    letI := inverseExactPairing h X
    unitEquiv k H (linear (ε_ (inverseDual h X) X)
      ((tensorEquiv X (inverseDual h X)).symm (x ⊗ₜ[k] φ))) = inverseDualEquiv h X φ x := by
  let := inverseExactPairing h X
  refine Eq.trans ?_ (bidualIso_apply h X x φ)
  refine Eq.trans ?_ (dualEvaluation_apply (inverseDual h X) (linear (bidualIso h X).hom x) φ)
  rfl

/-- Under the same identifications, the cup is the usual coevaluation tensor
with the functional before the vector. -/
theorem inverseCoevaluation_apply :
    letI := inverseExactPairing h X
    TensorProduct.map (inverseDualEquiv h X).toLinearMap LinearMap.id
        (tensorEquiv (inverseDual h X) X
          (linear (η_ (inverseDual h X) X) ((unitEquiv k H).symm 1))) =
      TensorProduct.comm k X.obj (Module.Dual k X.obj) (coevaluation k X.obj 1) := by
  let := inverseExactPairing h X
  exact coevaluation_of_pairing (forget k H) (inverseDual h X) X (inverseDualEquiv h X)
    (inverseEvaluation_apply h X)

/-- EGNO 5.3.8. Both antipode operations give duals on the right comodule category. -/
@[instance_reducible] def rigidCategory : RigidCategory (FiniteRightComodule k H) where
  leftDual A := { leftDual := inverseDual h A, exact := inverseExactPairing h A }

/-- The category is a tensor category even when the coalgebra is infinite dimensional. -/
theorem isTensorCategory :
    letI := rigidCategory h
    IsTensorCategory k (FiniteRightComodule k H) := by
  let := rigidCategory h
  exact { unit_scalars := (ringCategory k H).unit_scalars }

/-- The tensor category used in the reverse construction in EGNO 5.4.1(3). -/
abbrev tensorCategory : TensorCategory k (FiniteRightComodule k H) := by
  letI := rigidCategory h
  letI := isTensorCategory h
  exact TensorCategory.ofExisting k _

end CatLib.FiniteRightComodule
