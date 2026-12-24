/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:08:02 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DualAction
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRFactorizable

/-! # The GHS conventions for the Drinfeld double

The transpose of the antipode translates the opposite convolution product
into the usual one. Combined with the dual-first normal form of the
double this yields (4.7)–(4.8) on the same Hopf algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H

/-- From the reversed convolution algebra to the dual algebra used in
CatLib's construction of the Drinfeld double. -/
def toDoubleDual : (A) ≃ₐ[k] D :=
  AlgEquiv.ofLinearEquiv
    (show (A) ≃ₗ[k] D from
      ((oppositeEquiv k H).symm.toLinearEquiv ≪≫ₗ
        (MulOpposite.opLinearEquiv k).symm ≪≫ₗ dualAntipode k H))
    (by
      change dualAntipode k H (1 : D) = 1
      rw [← dualCopAntipode_one k H, dualCopAntipode, LinearEquiv.apply_symm_apply,
        ← dualCopAntipode, dualCopAntipode_one])
    (by
      intro f g
      change dualAntipode k H ((oppositeEquiv k H).symm (f * g)).unop = _
      rw [map_mul]
      exact dualAntipode_mul k H (show D from g) (show D from f))

@[simp]
theorem toDoubleDual_apply (f : A) : toDoubleDual k H f = dualAntipode k H (show D from f) :=
  rfl

/-- The canonical embedding of the dual algebra in the convention of GHS. -/
def ofReverse : (A) →ₐ[k] B :=
  (ofDual k H).comp (toDoubleDual k H).toAlgHom

theorem ofReverse_injective : Function.Injective (ofReverse k H) :=
  (ofDual_injective k H).comp (toDoubleDual k H).injective

/-- The dual-first normal form of GHS (4.7). -/
def doubleSpace : (A) ⊗[k] H ≃ₗ[k] B :=
  TensorProduct.congr (toDoubleDual k H).toLinearEquiv (LinearEquiv.refl _ _) ≪≫ₗ
    reverseOrderedEquiv k H

@[simp]
theorem doubleSpace_tmul (f : A) (h : H) :
    doubleSpace k H (f ⊗ₜ[k] h) = ofReverse k H f * ofAlgebra k H h :=
  reverseOrderedEquiv_tmul k H (toDoubleDual k H f) h

theorem antipode_ofReverse (f : A) :
    antipode k (ofReverse k H f) = ofDual k H (show D from f) := by
  change antipode k (ofDual k H (dualAntipode k H (show D from f))) = _
  rw [antipode_ofDual, dualCopAntipode, LinearEquiv.symm_apply_apply]

end CatLib.DavydovYetter.Hopf
