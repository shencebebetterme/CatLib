/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:16:56 +08:00
-/
module
public import CatLib.Modular.PrimePowerLift
public import CatLib.Modular.ReductionLevel
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.FusionCategory.Grading.RotationBound

public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.FusionCategory.Indicators.InvertibleIndicator
public import CatLib.FusionCategory.Indicators.GeneralizedExponent
public import CatLib.FusionCategory.Center.ProjectiveCongruence

/-! # Frobenius–Schur indicators and the congruence subgroup theorem

The indicator formulas below use complex fusion categories. Rotation is
defined from a pivotal structure. The induction identities and the linear
modular action on the center use sphericality.
-/

/-! ## Ordinary indicators -/

-- The pivotal transpose acts on `Hom(X, Xᘁ)`. Its trace `ν₂(X)` vanishes
-- for non-self-dual simples and is `1` or `−1` for self-dual simples.
#check CatLib.secondIndicator
#check CatLib.secondIndicator_of_not_selfDual
#check CatLib.secondIndicator_selfDual

-- In positive degree `d = m + 1`, rotation on `Hom(𝟙, X^⊗d)` satisfies
-- `Rᵈ = 1` and `tr(R) ∈ ℚ(ζ_d)`. For invertible `X`, the trace is a
-- `d`-th root of unity if `X^⊗d ≅ 𝟙` and zero otherwise.
#check CatLib.cyclicRotationLinear
#check CatLib.cyclicRotationLinear_pow
#check CatLib.cyclicRotationTrace_mem
#check CatLib.invertible_rotation_indicator

-- For central induction `I` and `D = dim(C)`, the induced ribbon twist gives
-- `tr(θ(I(V))²) = D · ν₂(V)`. Higher positive powers use rotation on
-- the dual, `tr(θ(I(V))ᵈ) = D · tr(R on Hom(𝟙, (Vᘁ)^⊗d))`.
#check CatLib.spherical_induction_secondIndicator_all
#check CatLib.SphericalFusionCategory.induction_twist_trace_rotation

/-! ## Generalized indicators with a central simple label -/

-- For `i ∈ Irr(Z(C))` and forgetful functor `U`, take the trace of the
-- winding `Rˡ` on `Hom(U(i), V^⊗d)`. One full turn gives `Rᵈ = θᵢ⁻¹ · id`,
-- so increasing the winding by `d` multiplies the trace by `θᵢ⁻¹`.
#check CatLib.generalizedIndicator
#check CatLib.generalizedRotationLinear_pow_simple
#check CatLib.generalizedIndicator_add_degree
#check CatLib.generalizedIndicator_degree_one

/-! ## Arbitrary central objects and signed indices -/

-- Positive degree agrees with the preceding trace. Degree zero closes
-- a loop, and negative degree uses the dual object and opposite winding.
#check CatLib.signedIndicator_rep
#check CatLib.signedIndicator_zero_zero
#check CatLib.signedIndicator_zero_natCast
#check CatLib.signedIndicator_zero_neg_natCast
#check CatLib.signedIndicator_iso
#check CatLib.signedIndicator_neg
#check CatLib.signedIndicator_eq_sum
#check CatLib.signedIndicator_conj
#check CatLib.signedIndicator_isIntegral

/-! ## The twist level and cyclotomic fields -/

-- Vafa's theorem makes `N = lcmᵢ ord(θᵢ)` positive for a ribbon fusion
-- category. A simultaneous period of the simple twists is a multiple of `N`.
#check CatLib.Vafa.simpleTwist_isOfFinOrder
#check CatLib.FusionCenter.ribbonTwistLevel
#check CatLib.FusionCenter.ribbonTwistLevel_dvd_iff

-- For a spherical `C` and a positive common period `N` of the induced twists
-- of `Z(C)`, dimensions in `C` and normalized center entries lie in `ℚ(ζ_N)`.
#check CatLib.FusionCenter.pivotalDimension_mem_twistLevelField
#check CatLib.FusionCenter.normalized_sMatrix_mem_twistLevelField

-- At every common twist period the values lie in the cyclotomic integer
-- ring. A power coprime to the period and degree multiplies the winding.
#check CatLib.signedIndicator_mem_cyclotomicRing
#check CatLib.signedIndicator_cyclotomic_action
#check CatLib.generalizedIndicators_at_exponent

/-! ## Frobenius–Schur exponent -/

-- The dimension-weighted sum tests the twist level over an algebraically
-- closed field of characteristic zero, including for degenerate braidings.
#check CatLib.FusionCenter.ribbonIndicatorNumerator
#check CatLib.FusionCenter.ribbonTwistLevelOver_dvd_iff_bantay_mass
#check CatLib.FusionCenter.ribbonTwistLevelOver_dvd_iff_bantay

-- For complex modular categories, the same formula computes the actual
-- rotation traces. Simple representatives suffice to recover the exponent.
#check CatLib.FusionCenter.modular_rotationIndicator
#check CatLib.FusionCenter.ribbonTwistLevel_dvd_iff_simple_rotation
#check CatLib.frobeniusSchurExponent_eq_orderOf_twists
#check CatLib.rotationExponent_eq_orderOf_twists

/-! ## Linear and projective modular actions -/

-- The linear action on `Z(C)` uses the normalized Hopf matrix and inverse
-- twists. At its twist level `N`, it descends to `SL(2, ℤ/Nℤ)`, and
-- `Γ(m) ≤ ker ρ ↔ N ∣ m` detects the exact level.
#check CatLib.FusionCenter.centerModularRepresentation
#check CatLib.FusionCenter.center_gamma_le_ker_iff
#check CatLib.FusionCenter.centerCongruenceMatrices

-- For any complex modular category, the corresponding projective action
-- has the same exact-level criterion and finite image. A linear lift of
-- these projective generators acts by scalars on `Γ(N)`.
#check CatLib.FusionCenter.ribbonProjectiveRepresentation
#check CatLib.FusionCenter.ribbon_projective_gamma_le_ker_iff
#check CatLib.FusionCenter.ribbon_projective_range_finite
#check CatLib.FusionCenter.ribbon_linearLift_scalar_on_gamma

-- Every lift in characteristic zero has exact level n with N ∣ n ∣ 12N.
#check CatLib.FusionCenter.card_ribbon_linearLifts
#check ModularGroup.mk_comp_eq_iff
#check CatLib.FusionCenter.ribbon_linearLift_order_eq_lcm
#check CatLib.FusionCenter.ribbon_linearLift_level_dvd
#check CatLib.FusionCenter.ribbon_linearLift_order_dvd
#check CatLib.FusionCenter.ribbon_linearLift_gamma_le_ker_iff
#check CatLib.FusionCenter.ribbon_linearLift_range
#check CatLib.FusionCenter.ribbon_linearLift_mem_levelField
#check CatLib.FusionCenter.ribbon_linearLift_model

-- Consequences for the integral model at this exact level.
#check CatLib.FusionCenter.ribbon_linearLift_integral_model
#check CatLib.FusionCenter.ribbon_linearLift_mem_integralAway
#check CatLib.FusionCenter.ribbon_linearLift_hermitian_model
#check CatLib.FusionCenter.ribbon_linearLift_free_of_prime_power
#check CatLib.FusionCenter.ribbon_linearLift_reduction_level

-- General reduction of a lattice action and the tower at a prime-power root.
#check MonoidHom.finite_reduction
#check MonoidHom.cyclotomic_reduction
#check MonoidHom.eventually_ker_modIdeal_pow
#check IsPrimitiveRoot.residue_one_sub
#check Module.Basis.modIdeal_apply
