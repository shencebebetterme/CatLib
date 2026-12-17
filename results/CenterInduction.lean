/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:20:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.InductionProjectionFormula
public import CatLib.FusionCategory.Center.RelativeAdjunction
public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Center.RestrictionGram
public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Center.PivotalGaussSums

/-! # Drinfeld centers, induction and character projectors

Write `U : Center C ⥤ C` for forgetting a half-braiding and `I` for
its right adjoint. For nondegeneracy, modularity and the dimension of
the center, see `results.ModularCategories`.
-/

/-! ## Half-braidings and the relative center -/

-- For a monoidal functor `F : D ⥤ C`, a relative half-braiding moves `X`
-- across each `F.obj Y` by an isomorphism `X ⊗ F.obj Y ≅ F.obj Y ⊗ X`.
#check CatLib.RelativeHalfBraiding
#check CatLib.RelativeCenter
#check CatLib.RelativeCenter.forget

-- Restriction evaluates an ordinary half-braiding on the image of `F`.
-- Taking `F = 𝟭 C` recovers the Drinfeld center.
#check CategoryTheory.HalfBraiding
#check CategoryTheory.Center
#check CategoryTheory.Center.forget
#check CatLib.RelativeCenter.restrict
#check CatLib.RelativeCenter.equivIdentity

-- Left rigidity makes lax half-braidings invertible. Duals lift to the center.
-- For a fusion category over an algebraically closed field of characteristic
-- zero, the center itself carries a fusion category structure.
#check CatLib.FusionCenter.halfBraidingOfLax
#check CatLib.FusionCenter.centerRigid
#check CatLib.FusionCategory.center

/-! ## Computing the right adjoint -/

-- The carrier of `I(V)` is the biproduct of `(i.rep ⊗ V) ⊗ i.repᘁ` over
-- simple classes. Maps into it represent natural families `A ⊗ X ⟶ X ⊗ V`.
#check CatLib.FusionCenter.inductionEnd
#check CatLib.FusionCenter.inductionEndEquiv
#check CatLib.FusionCenter.centralInductionObj
#check CatLib.FusionCategory.centralInduction

-- The projection formula gives `I(U(Z) ⊗ V) ≅ Z ⊗ I(V)`. The relative
-- forgetful functor for a fusion subcategory also admits a right adjoint.
#check CatLib.centralRightAdjoint_projection
#check CatLib.centralInduction_projection
#check CatLib.FusionCenter.relativeInductionAdjunction

/-! ## Multiplicities and the induced unit -/

-- The multiplicity of `b` in `I(i)` is the multiplicity of `i` in `U(b)`.
-- With one row per central simple, the restriction matrix `M` satisfies
-- `M.transpose * M = t.restrictionGram` for the numbered fusion table `t`.
#check CatLib.FusionCenter.restrictionCoeff
#check CatLib.FusionCenter.adjoint_multiplicity
#check CatLib.FusionTable.restrictionGram
#check CatLib.FusionTable.restrictionGram_eq_transpose_mul
#check CatLib.FusionTable.Realization.prescribedRows_test

-- Over `ℂ`, the Gram entry at `i,j` is `∑ l, dim Hom(i ⊗ l, l ⊗ j)`.
-- For invertible `i`, its diagonal entry is bounded by the rank of `C`.
#check CatLib.FusionCenter.induction_gram_tensor
#check CatLib.FusionCenter.induction_gram_le_rank

-- Over `ℂ`, the endomorphism dimension of `I(𝟙_ C)` is the rank of `C`.
-- For a twist induced by the pivot, every constituent of this object has twist one.
#check CatLib.inducedUnit_end_finrank
#check CatLib.inducedUnitSupport
#check CatLib.inducedUnitSupport_twist

/-! ## Gauss sums of pivotal centers -/

-- Each simple in the restriction of a central simple has the same slope
-- `d(iᘁ) / d(i)`. Thus either trace on `I(i)` gives the same first inverse
-- twist moment, equal to `dim(C)` at the unit and zero elsewhere.
#check CatLib.pivotalSlopeAut
#check CatLib.FusionCenter.pivotalDimension_dual_restriction
#check CatLib.FusionCenter.induction_inverseTwist_side

-- Lin, Wang and Zheng, Theorem 1.1. For any pivot over `ℂ`, the sum
-- `∑ X, dᵃ(X) * dᵇ(X) * θₓ ^ ε` over the center is `dim(C)` for either sign.
#check CatLib.PivotalSide.dim
#check CatLib.Vafa.balancedTwist_isOfFinOrder
#check CatLib.FusionCenter.pivotal_center_gaussSum

-- The paper uses the reversed braiding. Its twist at `X` is `θ(Xᘁ)⁻¹`.
#check CatLib.FusionCenter.reversePivotalTwistScalar_eq
#check CatLib.FusionCenter.pivotal_center_gaussSum_reverse

/-! ## Formal codegrees as traces -/

-- For a character invariant under duality, the transfer sum divided by its
-- nonzero codegree `∑ i, χ([i]) ^ 2` gives an idempotent on the induced unit.
#check CatLib.CharacterProjector.codegree
#check CatLib.CharacterProjector.projector
#check CatLib.CharacterProjector.projector_idempotent

-- In the spherical case its trace is `dim(C) / codegree χ`. The quotient
-- is an object dimension. With the dual on the second character factor
-- the corresponding result works for general one-dimensional characters.
#check CatLib.CharacterProjector.projector_trace
#check CatLib.CharacterProjector.quotient_is_dimension
#check CatLib.CharacterProjector.dualCodegree
#check CatLib.CharacterProjector.dual_quotient_is_dimension
