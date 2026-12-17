/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:49:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.TensorCategory.CoendReconstruction.AntipodeConvolution
public import CatLib.TensorCategory.CoendReconstruction.AntipodeInverse

/-! # The Hopf algebra of matrix coefficients (EGNO 5.4.1)

Mathlib's Hopf algebra requires the two antipode identities. For EGNO's
stronger convention, bijectivity follows from the second duality. The coend
and the source category may both be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [HasCoend (bifunctor F)]
    [∀ X, FiniteDimensional k (F.obj X)] [RightRigidCategory C]

/-- EGNO 5.4.1(2). Left duals in the book's convention give the coend an antipode. -/
instance hopfAlgebra : HopfAlgebra k (Coend F) where
  toBialgebra := bialgebra F
  antipode := antipode F
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul F
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul F

theorem hopfAntipode_eq : HopfAlgebra.antipode k (A := Coend F) = antipode F := rfl

variable [LeftRigidCategory C]

/-- EGNO 5.4.1(3). The second duality gives a Hopf algebra in EGNO's convention. -/
theorem hasBijectiveAntipode : HasBijectiveAntipode k (Coend F) := antipode_bijective F

/-- Transposing this linear equivalence recovers the endomorphism antipode. -/
def antipodeEquiv : Coend F ≃ₗ[k] Coend F where
  __ := antipode F
  invFun := inverseAntipode F
  left_inv := inverseAntipode_leftInverse F
  right_inv := inverseAntipode_rightInverse F

/-- The antipode on the full space of natural endomorphisms is bijective
as well. Dualization here does not require reflexivity of the coend. -/
theorem end_antipode_bijective : Function.Bijective (FiberEnd.antipode k F) := by
  let e := ((endEquivDual F).trans (antipodeEquiv F).dualMap).trans (endEquivDual F).symm
  suffices he : ⇑(FiberEnd.antipode k F) = ⇑e from he.symm ▸ e.bijective
  funext a
  apply (endEquivDual F).injective
  dsimp only [e, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.ext fun z => (evaluate_antipode F a z).symm

end CatLib.MatrixCoefficient
