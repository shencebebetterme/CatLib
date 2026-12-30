/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:15:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.VermaRadical
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericEquivalence
public import CatLib.HopfAlgebra.Quantum.HighestWeight.SignTwist

public import CatLib.HopfAlgebra.Quantum.CompleteReducibility
public import CatLib.HopfAlgebra.Quantum.RationalParameter
public import CatLib.HopfAlgebra.Quantum.SL2.VermaRMatrix
public import CatLib.HopfAlgebra.Quantum.WeightLattice

public import CatLib.OperatorAlgebra.Planar.Graph.Dimension
public import CatLib.OperatorAlgebra.FiniteTrace.TracialState

public import CatLib.HopfAlgebra.Quantum.Affine.Character.RepresentationRing
public import CatLib.HopfAlgebra.Quantum.Affine.Character.Theorems.Algorithm
public import CatLib.HopfAlgebra.Quantum.Affine.Character.Theorems.Fundamental

public import CatLib.HopfAlgebra.Quantum.Affine.ZeroModes
public import CatLib.HopfAlgebra.Quantum.Affine.Classification

public import CatLib.HopfAlgebra.Quantum.Cartan.RootPairing
public import CatLib.HopfAlgebra.Quantum.SmallDimensionLower
public import CatLib.HopfAlgebra.Quantum.SteinbergTheorem
public import CatLib.HopfAlgebra.Quantum.Yangian.Classification

public import CatLib.OperatorAlgebra.CompactQuantumGroup.Decomposition
public import CatLib.OperatorAlgebra.CompactQuantumGroup.FreeOrthogonal.Classification
public import CatLib.OperatorAlgebra.CompactQuantumGroup.FreeOrthogonal.SUqEquivalence
public import CatLib.OperatorAlgebra.CompactQuantumGroup.Haar
public import CatLib.OperatorAlgebra.CompactQuantumGroup.HopfAlgebra

public import CatLib.HopfAlgebra.Quantum.SchurWeyl

public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import CatLib.HopfAlgebra.Exponent.Dimension
public import CatLib.HopfAlgebra.HigherIndicators.Second
public import CatLib.HopfAlgebra.PrimeDimensionClassification
public import CatLib.HopfAlgebra.QuantumDouble.SemisimpleRibbon
public import CatLib.HopfAlgebra.QuantumDouble.SimpleDimension
public import CatLib.HopfAlgebra.DoubleCenter.CentralComparison
public import CatLib.TensorCategory.Center.CentralMonad
public import CatLib.HopfAlgebra.GrouplikeLines
public import CatLib.HopfAlgebra.SubalgebraFreeness
public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import CatLib.HopfAlgebra.Quantum.FRT.Braiding
public import CatLib.HopfAlgebra.Quantum.JimboHecke
public import CatLib.HopfAlgebra.Quantum.HopfUniqueness
public import CatLib.HopfAlgebra.Quantum.OneDimensional
public import CatLib.HopfAlgebra.Quantum.QuantumGroup
public import CatLib.HopfAlgebra.Quantum.TwistedDoubleR
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # Hopf algebras and quantum groups

The first sections concern ordinary coalgebras and Hopf algebras. The
twisted double illustrates how an associator modifies coassociativity.
-/

/-! ## Coalgebras and the finite dual -/

-- A right coaction has the form `ρ : V →ₗ[k] V ⊗[k] C`. Over a field,
-- the assignment `g ↦ k ∙ g` identifies grouplikes with one-dimensional subcoalgebras.
#check CatLib.RightCoaction
#check CatLib.groupLikeEquivSubcoalgebraLine

-- The finite dual `A°` of a k-algebra consists of linear forms vanishing on
-- some two-sided ideal of finite codimension. Its coproduct and counit satisfy
-- `Δ(f)(a,b) = f (a * b)` and `ε(f) = f 1`, even for infinite-dimensional A.
#check CatLib.finiteDual
#check CatLib.FiniteDual.comul_eval
#check CatLib.FiniteDual.counit_apply

-- If every finite-dimensional representation of A is zero, then `A° = ⊥`.
#check CatLib.FiniteDual.eq_bot_of_no_finite_dimensional_modules

/-! ## Antipodes, integrals and primitive elements -/

-- For a Hopf algebra over a commutative semiring, `Δ ∘ S = (S ⊗ S) ∘ flip ∘ Δ`.
#check CatLib.comul_antipode_reverse

-- The image of every Hopf map admits restricted structure. For an embedding
-- both actions on the ambient algebra are free with the same multiplicity.
#check CatLib.isHopfSubalgebra_range
#check CatLib.hopf_image_freeness
#check CatLib.hopf_embedding_bases
#check CatLib.hopf_embedding_finrank_dvd

-- Integral lines over any field, including the character in Radford's formula.
#check CatLib.IntegralPairing.left_line
#check CatLib.IntegralPairing.right_line
#check CatLib.IntegralPairing.exists_frobenius
#check CatLib.IntegralPairing.semisimple_iff_unique_normalized
#check CatLib.IntegralPairing.semisimple_iff_integral_sq
#check CatLib.IntegralPairing.semisimple_iff_integral_idempotent
#check CatLib.IntegralPairing.modulus_character
#check CatLib.IntegralPairing.coincident_iff_distinguishedCharacter
#check CatLib.HopfModulus.antipode_fourth
#check CatLib.finite_antipode_order_dvd

-- Classification after splitting and uniqueness, including the antipode.
#check CatLib.PrimeDimension.kacZhu_baseChange
#check CatLib.PrimeDimension.cyclic_groupLike
#check CatLib.PrimeDimension.unique_of_prime

-- The indicator is evaluated on the same normalized integral in every degree.
#check CatLib.HigherIndicator.indicator_eq
#check CatLib.HigherIndicator.two_eq_zero_iff
#check CatLib.HigherIndicator.two_eq_one_iff
#check CatLib.HigherIndicator.two_trichotomy_and_neg_one

-- The order of the Drinfeld element agrees with the convolution period
-- when the antipode is involutive.
#check CatLib.HopfExponent.exponent_eq_sweedler_of_involutive
#check CatLib.HopfExponent.sweedler_cauchy
#check CatLib.HopfExponent.sweedler_triangular
#check CatLib.HopfExponent.cubic_charZero

-- For finite G over any field, `∑ g : G, single g 1` is a two-sided integral in `k[G]`.
#check CatLib.groupAlgebra_sum_mem_integrals

-- A primitive element of a finite-dimensional bialgebra in characteristic zero vanishes.
#check CatLib.finiteBialgebra_primitive_eq_zero

/-! ## The Faddeev–Reshetikhin–Takhtajan construction -/

#check CatLib.FRTAlgebra.existsUnique_comul_counit
#check CatLib.FRTAlgebra.isComatrix_gen
#check CatLib.FRTAlgebra.existsUnique_form
#check CatLib.LeftComod.braidingEquiv
#check CatLib.FRTAlgebra.existsUnique_braiding
#check CatLib.QuantumGroup.jimboRMatrix_hecke
#check CatLib.QuantumGroup.jimboHecke_generator
#check CatLib.QuantumGroup.GL.hecke_gl_commute
#check CatLib.QuantumGroup.GL.hecke_gl_double_centralizer
#check CatLib.QuantumSchurWeyl.schurWeylSplit
#check CatLib.QuantumSchurWeyl.schurSpace_nontrivial
#check CatLib.QuantumSchurWeyl.schurWeylSplit_apply

/-! ## Quantum sl₂ and twists -/

-- The algebra presentation of `U_q(sl₂)` uses `E, F, K, Kinv`. For `q ≠ ±1`,
-- its commutator relation reads `E * F - F * E = (q - q⁻¹)⁻¹ • (K - Kinv)`.
#check CatLib.QuantumSL2Generator.Relation
#check CatLib.QuantumSL2
#check CatLib.quantumInteger

-- The three generator formulas specify one Hopf structure on U.
-- In dimension one every toral sign can be chosen independently.
#check CatLib.QuantumGroup.existsUnique_hopfAlgebra
#check CatLib.QuantumGroup.characterEquiv
#check CatLib.QuantumGroup.oneDimensionalEquiv
#check CatLib.QuantumGroup.oneDimensional_generators
#check CatLib.QuantumGroup.card_oneDimensional

-- A bialgebra twist satisfies the cocycle equation and both counit normalizations.
-- For two quasi-fiber structures on the same functor, `J₂ ≫ J₁⁻¹` compares their tensor maps.
#check CatLib.IsBialgebraTwist
#check CatLib.QuasiFiberStructure.twist_comp

-- In a quasi-bialgebra the associator `Φ` conjugates the iterated coproducts.
-- A normalized invertible two-tensor `J` changes `Δ(x)` to `J⁻¹ * Δ(x) * J` and modifies `Φ`.
#check CatLib.QuasiBialgebra
#check CatLib.QuasiBialgebra.Twist.twistedDelta
#check CatLib.QuasiBialgebra.Twist.twistedAssociator

-- A quasi-antipode consists of `S, α, β` satisfying the contraction and triangle identities.
-- The quasi-Hopf condition requires such data with bijective S.
#check CatLib.QuasiAntipode
#check CatLib.QuasiBialgebra.IsQuasiHopf

/-! ## Universal R-matrices and ribbon elements -/

-- For an ordinary Hopf algebra the two hexagons accompany `Δᵒᵖ(x) = R * Δ(x) * R⁻¹`.
-- Cocommutativity and a bijective antipode give the triangular structure with `R = 1`.
#check CatLib.QuasitriangularStructure
#check CatLib.QuasitriangularStructure.ofCocommutative_isTriangular

-- A ribbon element has `Δ(v) = (v ⊗ v) * (R₂₁ * R)⁻¹`. If `R₂₁ = R⁻¹`, take `v = 1`.
#check CatLib.QuasitriangularStructure.universalRMatrix
#check CatLib.QuasitriangularStructure.triangular_iff
#check CatLib.QuasitriangularStructure.isFactorizable_iff
#check CatLib.QuasitriangularStructure.simple_finrank_dvd
#check CatLib.QuasitriangularStructure.sq_simple_finrank_dvd
#check CatLib.QuantumDouble.simple_finrank_dvd
#check CatLib.QuantumDouble.simple_presented_finrank_dvd
#check CatLib.QuasitriangularStructure.RibbonElement
#check CatLib.QuasitriangularStructure.ribbonOne
#check CatLib.QuasitriangularStructure.ribbonEquiv
#check CatLib.QuasitriangularStructure.MapsR.ribbonEquiv

-- The center, the presentation and the tensor product model have the same R.
#check CatLib.QuantumDouble.bialgebraComparison
#check CatLib.QuantumDouble.tensorModel
#check CatLib.QuantumDouble.tensorModel_mapsR
#check CatLib.QuantumDouble.presentedTensorModel_mapsR
#check CatLib.QuantumDouble.tensorModel_center_fiberEquivalent

-- Kauffman–Radford on the same distinguished pair as the fourth-power identity.
#check CatLib.HopfModulus.HasRibbonRoot
#check CatLib.QuantumDouble.ribbon_iff
#check CatLib.QuantumDouble.presented_repRibbon_iff
#check CatLib.HopfModulus.hasRibbonRoot_of_involutive
#check CatLib.QuantumDouble.hasRepRibbon

/-! ## Central Hopf monads and induction

The right exact functor category constructs the coends over any field.
The comparison with induction to the double uses the monoidal opposite
because the representations are left modules.
-/

#check CatLib.HopfDouble.universalRex
#check CatLib.HopfDouble.hasCentralCoends
#check CatLib.HopfDouble.finiteCenter
#check CatLib.HopfDouble.finiteDouble
#check CatLib.HopfDouble.Centralizer.central_quasitriangular
#check Hopf.FDRep.inductionMonad_fusion
#check Hopf.FDRep.inductionComparison_strict
#check Hopf.FDRep.inductionMatrix_app
#check Hopf.FDRep.inductionMatrix_normalized
#check CatLib.QuantumDouble.induction_hopf
#check CatLib.QuantumDouble.central_iso_induction

/-! ## The twisted quantum double

Fix a finite group G, a field k and a normalized associator cocycle
`ω : G → G → G → kˣ`. Write `E(g,x)` for the basis element indexed by `(g,x)`.
The full quasi-Hopf theorem and the braided equivalence for its representations
are in `results.PointedAndGroupTheoretical`.
-/

-- The flux projections `p_g = E(g,1)` form a complete orthogonal family.
-- Their coproduct `Δ(p_g) = ∑ a, p_a ⊗ p_(a⁻¹*g)` has no cocycle factors.
#check CatLib.TwistedDouble.projections
#check CatLib.TwistedDouble.coproduct_projection

-- Left multiplication by Φ on the tensor of `E(a,x), E(b,x), E(c,x)` has
-- eigenvalue `(ω a b c)⁻¹`. The antipode is a bijection to the opposite algebra.
#check CatLib.TwistedDouble.associator_mul_triple
#check CatLib.TwistedDouble.antipode_bijective

-- The units `U_a = ∑ g, E(g,a)` give the invertible two-tensor `R = ∑ a, p_a ⊗ U_a`.
#check CatLib.TwistedDouble.translation
#check CatLib.TwistedDouble.rMatrix

-- Highest weights and the bimodule decomposition
#check CatLib.QuantumGroup.GL.schurModule_highest
#check CatLib.QuantumGroup.GL.schurModule_unique
#check CatLib.QuantumGroup.GL.schurSpecht_simple_pairwise
#check CatLib.QuantumGroup.GL.schurWeyl_decomposition

-- The decomposition with the Specht specialization and uniqueness statements
#check CatLib.QuantumGroup.GL.schurWeyl

-- Compact matrix quantum groups and free orthogonal quantum groups
#check CatLib.CompactMatrixQuantumGroup.existsUnique_isHaarState
#check CatLib.CompactMatrixQuantumGroup.exists_irreducible_decomposition
#check CatLib.CompactMatrixQuantumGroup.IsHopfStarSubalgebra.comul_star
#check CatLib.CompactMatrixQuantumGroup.freeOrthogonal_isMonoidallyEquivalent_SUq
#check CatLib.CompactMatrixQuantumGroup.freeOrthogonal_monoidal_classification

-- Cartan data and finite-dimensional Yangian modules
#check CatLib.QuantumGroup.CartanDatum.exists_of_base
#check CatLib.QuantumGroup.CartanDatum.isIndecomposable_iff_connected
#check CatLib.QuantumGroup.Yangian.irreducible_classification

-- Quantum affine generators and Drinfeld polynomials
#check CatLib.QuantumGroup.QuantumAffine.zeroModes
#check CatLib.QuantumGroup.QuantumAffine.simple_typeOne_classification

-- Screening operators and the Frenkel–Mukhin algorithm
#check CatLib.QuantumGroup.QuantumAffine.qCharacterRingEquiv
#check CatLib.QuantumGroup.QuantumAffine.RepGroup.of_tensor
#check CatLib.QuantumGroup.QuantumAffine.algorithm_computes_qCharacter
#check CatLib.QuantumGroup.QuantumAffine.fundamentalModule_special

-- Graph planar algebras and finite-dimensional traces
#check CatLib.ShadedPlanar.exists_embedding_graphPlanarAlgebra
#check CatLib.ShadedPlanar.finrank_le_card_loops
#check CatLib.FiniteTrace.isFaithfulTracialState_iff

-- Triangular decomposition, complete reducibility and the Verma R-matrix
#check CatLib.QuantumGroup.LatticeDatum.triangularEquiv
#check CatLib.QuantumGroup.isSemisimpleModule_of_finiteDimensional
#check CatLib.QuantumSL2.Verma.braiding_eq_flip_R

-- Simple modules of generic finite type
#check CatLib.QuantumGroup.exists_equiv_tensor_oneDim

-- Highest weights and Weyl characters in finite type
#check CatLib.QuantumGroup.existsUnique_dominant_equiv_simpleModule
#check CatLib.QuantumGroup.sSup_eq_vermaPowSub
#check CatLib.QuantumGroup.isSimpleModule_vermaModule_of_neg
#check CatLib.QuantumGroup.CartanDatum.IsFiniteType.weylAlternant_rho_mul_weylCharacter

/-! ## Ordinary type-one representations and the representation ring

For any Cartan datum `D` over a field `k`, assume that `D.q` has infinite
multiplicative order. Formal characters of finite-dimensional type-one modules
add on short exact sequences and multiply on tensor products. These identities
give a homomorphism from the Grothendieck ring to the integral group ring of
the weight lattice.
-/

#check CatLib.QuantumGroup.FiniteTypeOne.tensorCategory
#check CatLib.QuantumGroup.FiniteTypeOne.rootCharacter_shortExact
#check CatLib.QuantumGroup.FiniteTypeOne.formalCharacter_tensor
#check CatLib.QuantumGroup.FiniteTypeOne.characterRingHom
#check CatLib.QuantumGroup.FiniteTypeOne.characterRingHom_of

-- Now take a finite index set, D of finite type and an algebraically closed
-- field k with 2 ≠ 0. Keep the assumption that q has infinite order.
-- For dominant x and y a single finite list of dominant weights zⱼ gives both
-- an intertwining isomorphism L(x) ⊗ L(y) ≅ ⨁ⱼ L(zⱼ) and χₓ χᵧ = ∑ⱼ χ(zⱼ).
#check CatLib.QuantumGroup.exists_tensorRep_highestSimple_equiv

-- Dominant weights index the simple classes. Their formal characters are
-- the Weyl characters, and their classes form an integral basis.
-- The character identifies the representation ring with ℤ[P]ᵂ, where P is
-- the weight lattice. It also distinguishes actual objects up to isomorphism.
#check CatLib.QuantumGroup.FiniteTypeOne.exists_decomposition
#check CatLib.QuantumGroup.FiniteTypeOne.simpleClassEquiv
#check CatLib.QuantumGroup.FiniteTypeOne.highestWeight
#check CatLib.QuantumGroup.FiniteTypeOne.classifiedBy_highestWeight
#check CatLib.QuantumGroup.FiniteTypeOne.formalCharacter_highestObject
#check CatLib.QuantumGroup.FiniteTypeOne.highestBasis
#check CatLib.QuantumGroup.CartanDatum.mem_weylInvariants_iff
#check CatLib.QuantumGroup.FiniteTypeOne.characterRingEquiv
#check CatLib.QuantumGroup.FiniteTypeOne.characterRingHom_comp_injective
#check CatLib.QuantumGroup.FiniteTypeOne.formalCharacter_eq_iff

-- The coefficient of [L(z)] in [L(x)] [L(y)] is dim Hom(L(z), L(x) ⊗ L(y)).
-- It is the coefficient at z + ρ in the product of the Weyl alternant
-- at x + ρ with the Weyl character of y.
#check CatLib.QuantumGroup.FiniteTypeOne.highestBasis_repr_of
#check CatLib.QuantumGroup.FiniteTypeOne.tensor_multiplicity
#check CatLib.QuantumGroup.FiniteTypeOne.finrank_hom_tensor

-- At infinite order, restriction from Lusztig's integral weight modules is
-- fully faithful. Every ordinary highest-weight simple lifts. For finite type
-- under the hypotheses above this gives an equivalence of linear categories.
#check CatLib.QuantumGroup.Lusztig.fromOrdinary_surjective
#check CatLib.QuantumGroup.Lusztig.exists_highestSimple_action
#check CatLib.QuantumGroup.Lusztig.exists_weightBasis_of_generic
#check CatLib.QuantumGroup.Lusztig.WeightModule.restrict_full
#check CatLib.QuantumGroup.Lusztig.WeightModule.highest_mem_essImage
#check CatLib.QuantumGroup.Lusztig.WeightModule.restrict_isEquivalence
#check CatLib.QuantumGroup.Lusztig.WeightModule.simpleClassEquiv
#check CatLib.QuantumGroup.Lusztig.WeightModule.simpleClassEquiv_symm_eq_iff
#check CatLib.QuantumGroup.Lusztig.WeightModule.classifiedBy_highestWeight
#check CatLib.QuantumGroup.Lusztig.WeightModule.existsUnique_highestWeight
#check CatLib.QuantumGroup.Lusztig.WeightModule.isSemisimpleCategory

-- In characteristic zero the existing divided-power tensor structure
-- makes restriction strong monoidal. The same character ring and the
-- same tensor multiplicities work for the integral weight category.
#check CatLib.QuantumGroup.Lusztig.WeightModule.characterRingEquiv
#check CatLib.QuantumGroup.Lusztig.WeightModule.characterRingEquiv_of
#check CatLib.QuantumGroup.Lusztig.WeightModule.class_eq_iff
#check CatLib.QuantumGroup.Lusztig.WeightModule.tensor_decomposition

/-! ## Odd orders and the small quantum group

For normalized finite Cartan data and odd order greater than one, only
a G₂ factor requires excluding multiples of three. In characteristic zero the Serre
presentation identifies the primitives of the period quotient with the
classical Lie algebra. Quantum Frobenius maps onto its enveloping algebra
and has the small quantum group as its normal Hopf kernel.
-/
#check CatLib.QuantumGroup.CartanDatum.IsFiniteType.coprime_d
#check CatLib.QuantumGroup.CartanDatum.IsFiniteType.primitive_param
#check CatLib.QuantumGroup.CartanDatum.small_normal_and_kernel
#check CatLib.QuantumGroup.Lusztig.frobeniusProjection_dp
#check CatLib.QuantumGroup.Lusztig.serreComparison_surjective
#check CatLib.QuantumGroup.Lusztig.frobeniusTensor_flip
#check CatLib.QuantumGroup.Lusztig.existsUnique_restricted_weight
#check CatLib.QuantumGroup.Lusztig.frobeniusProjection_coinvariant_iff
#check CatLib.QuantumGroup.Lusztig.GradedHighest.small_irreducible
#check CatLib.QuantumGroup.Lusztig.GradedHighest.steinberg_irreducible
#check CatLib.Serre.injective_of_genE_ne_zero
#check CatLib.QuantumGroup.Lusztig.serreComparison_bijective
#check CatLib.QuantumGroup.CartanDatum.quantumFrobenius_torus
#check CatLib.QuantumGroup.CartanDatum.quantumFrobenius_dp
#check CatLib.QuantumGroup.CartanDatum.quantumFrobenius_exact
#check CatLib.QuantumGroup.Lusztig.smallTriMul_surjective
#check CatLib.QuantumGroup.Lusztig.finrank_smallToralPart
#check CatLib.QuantumGroup.Lusztig.GradedHighest.steinberg
#check CatLib.QuantumGroup.CartanDatum.steinberg
#check CatLib.QuantumGroup.Lusztig.Highest.integral_equiv
#check CatLib.QuantumGroup.Lusztig.rank_reducedSmall_lower

-- All dominant labels occur, without nonvanishing of quantum factorials.
-- In finite type the classical factor exists by descent through Frobenius.
#check CatLib.QuantumGroup.Lusztig.Realizable.of_finiteType
#check CatLib.QuantumGroup.Lusztig.exists_simple_integral_highest
#check CatLib.QuantumGroup.CartanDatum.exists_simple_serreHighest
#check CatLib.QuantumGroup.CartanDatum.steinberg_tensor_product
#check CatLib.QuantumGroup.Lusztig.Highest.raw_equiv
#check CatLib.QuantumGroup.CartanDatum.steinberg_of_irreducible
