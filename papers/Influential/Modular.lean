module

public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.VafaCentralChargeBound
public import CatLib.FusionCategory.Dimension.NondegenerateCategorical
public import CatLib.FusionCategory.MugerRibbonSplitting
public import CatLib.FusionCategory.Center.FactorizableCriterion
public import CatLib.TensorCategory.Center.TransparentObjects
public import CatLib.Modular.MugerCriterion
public import CatLib.Modular.GaloisPermutation
public import CatLib.Modular.GaloisParity
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.FusionCategory.Indicators.WindingArithmetic
public import CatLib.FusionCategory.Indicators.Exponent
public import CatLib.FusionCategory.Center.CongruenceIntersection
public import CatLib.FusionCategory.Center.ProjectiveGalois
public import CatLib.FusionCategory.Finiteness.ModularTwists
public import CatLib.FusionCategory.Dimension.Cauchy
public import CatLib.FusionCategory.Finiteness.RankFiniteness

/-! # Papers 01–13. Modularity, indicators and finiteness

See `Modular.md` for linked editions, hypotheses and scope. The source
numbers below refer to those editions. Throughout, `S` is the positive
Hopf link, `D = ∑ i, d i ^ 2`, and `t i` is the ribbon twist. CatLib's
translation uses the inverse twist. A rotation indexed by `n` has degree
`n+1`. The declarations below are proofs in their subject modules.
-/

open CatLib CatLib.FusionCenter

/-! ## 01. Verlinde. Fusion rules and modular transformations (1988) -/

-- Conjugation by the Hopf matrix diagonalizes every fusion operator.
-- Inverting gives the actual multiplicities of triples of simple objects.
#check fusionMatrix_conjugation_over
#check categorical_verlinde_over

/-! ## 02. Vafa. Toward classification of conformal theories (1988) -/

-- The twist on each simple has finite order. So does the normalized Gauss sum.
#check Vafa.simpleTwist_isOfFinOrder
#check normalizedGaussSum_isOfFinOrder

/-! ## 03. Müger. On the structure of modular categories (math/0201017) -/

-- Theorem 3.2 gives `A″ = A` and `dim(A) * dim(A′) = dim(C)`.
#check ClosedSimpleClasses.doubleCentralizer_of_ambient_nondegenerate
#check ClosedSimpleClasses.categoricalDim_mul_centralizer_spherical
-- Theorem 4.2. The functor restricts to `(X,Y) ↦ X ⊗ Y`.
#check ClosedSimpleClasses.nondegenerate_centralizer_iff
#check ClosedSimpleClasses.mugerBraidedEquivalence
#check ClosedSimpleClasses.mugerBraidedEquivalenceExterior
-- The exterior product of the two twists extends uniquely and is preserved on all objects.
#check DeligneTensorProduct.productEnd
#check DeligneTensorProduct.eq_productEnd_iff
#check ClosedSimpleClasses.multiplication_twist
#check ClosedSimpleClasses.muger_map_productEnd
#check ClosedSimpleClasses.muger_exists_productRibbon
#check ClosedSimpleClasses.mugerRibbonEquivalence
#check ClosedSimpleClasses.mugerRibbonSplitting

/-! ## 04. Shimizu. Non-degeneracy conditions (1602.06534) -/

-- Theorem 1.1, (2) ⇒ (4) even without semisimplicity.
#check DeligneTensorProduct.jointlyEpic_of_swap
#check DeligneTensorProduct.sum_of_swap
#check trivialMuger_of_fullyFaithful
#check trivialMuger_of_factorizable
-- Theorem 4.2, (2) ↔ (4) in the fusion case. The canonical functor
-- `C ⊠ Cʳᵉᵛ ⥤ Z(C)` is an equivalence exactly for trivial Müger center.
#check isFactorizable_iff_muger
#check RibbonStructure.isModular_iff_isMugerNondegenerate_over

/-! ## 05. Etingof. On Vafa's theorem for tensor categories (math/0207007) -/

-- Theorem 5.1 and the multiplicative form of Corollary 5.2. The twist
-- period divides `δ ^ 5` among algebraic integers, where `δ ^ 2 = D`.
#check Vafa.twistUnit_isOfFinOrder
#check modular_twistPeriod_divides_five_halves
#check centralChargeOrder_divides_five_halves

/-! ## 06. Coste–Gannon. Remarks on Galois symmetry (1994) -/

-- An automorphism permutes the characters. For `s = S / δ`, the
-- corresponding columns satisfy `σ (s i a) = ε a * s i (π a)`.
#check ModularDatum.galois_columns
#check ribbon_galois_signed_permutation
-- Every nonzero coupling in a natural modular invariant joins equal signs.
#check ribbon_galois_parity

/-! ## 07. Bantay. The Frobenius–Schur indicator in CFT (hep-th/9610192) -/

-- Equation (5) at the vacuum gives `ν₂` as a sum over pairs. Its
-- values on simples distinguish non-self-dual objects and both signs.
#check modular_secondIndicator
#check secondIndicator_of_not_selfDual
#check secondIndicator_selfDual

/-! ## 08. Ng–Schauenburg. Higher indicators for pivotal categories (math/0503167) -/

-- Theorem 5.1. Rotation satisfies `R^(n+1) = 1`. All winding traces are
-- cyclotomic integers, with complementary windings related by conjugation.
#check cyclicRotationTrace_iso
#check cyclicRotationLinear_pow
#check cyclicRotationTrace_pow_integral
#check cyclicRotationTrace_conj

/-! ## 09. Ng–Schauenburg. Indicators and exponents (math/0601012) -/

-- Theorems 4.1 and 5.5. Central induction computes the rotation trace.
-- Testing `νₘ(X) = dim(X)` on every object recovers the exact central twist order.
#check CatLib.induction_twist_trace_rotation
#check higherGaussSum_center
#check regularIndicator_eq_dimension_iff
#check frobeniusSchurExponent_dvd_iff
-- Theorems 7.5 and 7.7. Paired labels give the modular sum and the
-- same test detects the twist order in the original modular category.
#check modular_rotationIndicator
#check ribbonTwistLevel_dvd_iff_rotation

/-! ## 10. Ng–Schauenburg. Congruence subgroups and generalized indicators (0806.2493) -/

-- Theorems 6.7–6.8. At twist level `N`, the principal subgroups in the
-- kernel are precisely `Γ(m)` with `N ∣ m`.
#check center_gamma_le_ker_iff
#check ribbon_projective_gamma_le_ker_iff
#check ribbon_projective_range_finite

/-! ## 11. Bantay. The kernel of the modular representation (math/0102149) -/

-- Theorem 3, in the linear center action and the general projective action.
-- The kernel meets `Γ₁(N)` in exactly `Γ(N)`. The conductor is bounded by rank.
#check center_ker_inf_gammaOne
#check ribbon_projective_ker_inf_gammaOne
#check ribbonTwistLevel_dvd_rankBound

/-! ## 12. Dong–Lin–Ng. Congruence property in conformal field theory (1201.6644) -/

-- Lemma 4.2 and the projective part of Theorem II(iii). The same
-- permutation on Hopf characters controls `σ²(t i / t j)`.
#check centerSquaredTwistSymmetry
#check ribbon_galois_twist_ratios

/-! ## 13. Bruillard–Ng–Rowell–Wang. Rank-finiteness (1310.7050) -/

-- Theorems 3.9 and 3.1. The prime ideals containing the global dimension
-- are those containing the exponent. Rank bounds give finitely many
-- classes up to linear ribbon equivalence, forgetting the numbering.
#check categoricalCauchy_cyclotomic
#check ModularRankModel.finite
#check finite_modular_family_of_rank_le
