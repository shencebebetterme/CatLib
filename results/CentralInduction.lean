module

public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.DeligneFactorization
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # Central induction for fusion categories -/

-- Over an algebraically closed field, the functor that forgets a half-braiding
-- has central induction as its right adjoint.
#check CatLib.FusionCategory.centralInductionAdjunction

-- For any such right adjoint I and object V, the counit identifies the underlying
-- object of I(V) with the induction end, a direct sum of conjugates of V.
#check CatLib.FusionCenter.inductionComparison_isIso

-- For a fusion category over an algebraically closed field of characteristic zero,
-- the FP dimension of its Drinfeld center is the square of its own FP dimension.
#check CatLib.FusionCenter.globalFPDim_center

-- Every transparent object of the Drinfeld center is a finite sum of units,
-- for any fusion input over an algebraically closed field of characteristic zero.
#check CatLib.FusionCenter.isMugerNondegenerate_center

-- The two central sections of a nondegenerate braided fusion category induce
-- a braided equivalence from the Deligne product with its reverse to the center.
#check CatLib.FusionCenter.braidedDeligneFactorization
#check CatLib.FusionCenter.factorizationExteriorBraided
