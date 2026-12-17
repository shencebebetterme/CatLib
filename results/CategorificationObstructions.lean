/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:03:07 +08:00
-/
module

public import CatLib.FusionRing.Analysis.HigherSchur
public import CatLib.FusionCategory.Obstruction.Schur
public import CatLib.FusionCategory.GoodReduction.Pointed
public import CatLib.FusionCategory.GoodReduction.Valuation
public import CatLib.Models.TambaraYamagami.GoodReduction

/-! # Analytic and arithmetic obstructions to categorification -/

open CatLib CatLib.FusionMultiplicity

-- The Fourier transform sends the i-th point mass to `dᵢ • bᵢ`.
-- Dual convolution multiplies the i-th coefficients and divides by `dᵢ`.
#check FusionBialgebra
#check FusionBialgebra.convolution
#check FusionBialgebra.dualConvolution
#check BasedRingData.fusionBialgebra
#check BasedRingData.fourier_apply
#check BasedRingData.fourier_plancherel
#check BasedRingData.fourier_schur
#check BasedRingData.dualConvolution_coeff

-- A full character table reduces dual Schur positivity to finitely many
-- sums `∑ᵢ conj(αᵢ βᵢ) γᵢ / dᵢ`. Longer products give further inequalities.
#check FusionBialgebra.DualSchur
#check BasedRingData.schurSum
#check BasedRingData.dualSchur_iff
#check BasedRingData.higherSchur_nonneg

-- Pseudo-unitary braided realizations satisfy the test, even with a
-- nontrivial Müger center. A violating triple excludes unitary ribbon models.
#check FusionCenter.modular_character_product
#check braided_character_product
#check Categorification.dualSchur
#check Categorification.unitary_dualSchur
#check no_unitaryRibbon_categorification

-- Integral pointed categories specialize at every prime.
#check PointedForm
#check PointedForm.Fiber
#check PointedForm.compareFibers
#check PointedFusionCategory.exists_integral_form
#check PointedFusionCategory.good_reduction

-- A rigid recoupling model controls the pentagon and snake equations
-- in both fibers. Its exceptional primes form a finite set.
#check Rules.RigidForm
#check Rules.RigidForm.map
#check Rules.RigidForm.exists_finiteType_model
#check Rules.RigidForm.CanSpecialize.exists_fiber
#check RecouplingPresentation
#check HasRecouplingReduction
#check finite_bad_recoupling_primes
#check hasRecouplingReduction_iff_valuation
#check HasRecouplingReduction.valuation_fiber
#check Rules.RigidForm.canSpecialize_of_integralAway

-- A good prime cannot divide a simple squared norm. For group-theoretical
-- C it cannot divide any simple FP dimension. For `TY(A,χ,τ)`, `good ↔ p ∤ |A|`.
#check Rules.RigidForm.pairing_norm
#check HasRecouplingReduction.not_dvd_squaredNorm
#check HasRecouplingReduction.not_dvd_simple_square
#check IsGroupTheoreticalFusion.integral
#check IsGroupTheoreticalFusion.goodPrime_simple_dimension
#check TambaraYamagami.goodPrime_iff
