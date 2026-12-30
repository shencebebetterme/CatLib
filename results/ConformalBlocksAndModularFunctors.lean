/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:16:32 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenHandle
public import CatLib.Models.SlTwo.FusionOperators
public import CatLib.Models.SlTwo.AsymptoticFaithfulness
public import CatLib.Models.SlTwo.OddTwistIrreducible
public import CatLib.Models.SlTwo.HandleBlocks
public import CatLib.Models.SlTwo.CombAxis
public import CatLib.RepresentationTheory.Projective.CyclicExpansion
public import CatLib.NumberTheory.CyclicExpansion.Recovery
public import CatLib.Models.SlTwo.FourPuncturesAMU
public import CatLib.Models.SlTwo.LowLevelImage
public import CatLib.BraidGroup.BurauImage
public import CatLib.Models.SlTwo.DiskPairing
public import CatLib.Models.SlTwo.Habiro
public import CatLib.NumberTheory.Habiro.Interpolation
public import CatLib.NumberTheory.Habiro.Formal
public import CatLib.NumberTheory.Habiro.Specialization
public import CatLib.ModularFunctor.HeegaardDensity
public import CatLib.ModularFunctor.TorusFilling

public import CatLib.ConformalBlocks.Coinvariants
public import CatLib.CommutativeAlgebra.FreeThickenings
public import CatLib.ConformalBlocks.CurrentDescent
public import CatLib.ConformalBlocks.LogarithmicResidues
public import CatLib.ConformalBlocks.Thickening
public import CatLib.ConformalBlocks.KnizhnikZamolodchikov
public import CatLib.ConformalBlocks.Monodromy
public import CatLib.ConformalBlocks.TangentMarkings
public import CatLib.LieTheory.AffineCurrents
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.ModularFunctor.SphereBraids
public import CatLib.ModularFunctor.TorusProbes
public import CatLib.ModularFunctor.LoopConvention
public import CatLib.ModularFunctor.HandleExchange
public import CatLib.ModularFunctor.LevelThreeLinking
public import CatLib.ModularFunctor.GradedBlowup
public import CatLib.ModularFunctor.SpinIsometry
public import CatLib.ModularFunctor.SurfaceInvariants
public import CatLib.ModularFunctor.TorusCongruence

/-! # Conformal blocks and modular functors

The algebraic description uses coinvariants of a given current action.
The surface calculations take the handle object, sewing equivalences
or lift data as explicit inputs.
-/

/-! ## Marked points and current coinvariants -/

-- A marking assigns distinct points of a complex curve and a nonzero tangent at each.
-- In dimension one each `v ≠ 0` determines a unique cotangent `φ` with `φ v = 1`.
#check CatLib.ConformalBlocks.TangentMarking
#check CatLib.ConformalBlocks.existsUnique_normalizedCotangent

-- For a Lie algebra L acting on M over a commutative ring R, form `M ⧸ ⁅L,M⁆`.
-- Its dual identifies with the forms annihilating every `⁅x,v⁆`, without a finiteness assumption.
#check CatLib.ConformalBlocks.CurrentCoinvariants
#check CatLib.ConformalBlocks.currentAction_class_zero
#check CatLib.ConformalBlocks.conformalBlockEquivAnnihilator

-- Forming coinvariants commutes with reduction modulo a coefficient ideal.
#check CatLib.ConformalBlocks.coinvariants_modIdeal

-- A quotient by current relations leaves coinvariants unchanged.
-- Operator lifts differing by a scalar modulo the relations induce
-- identical projective operators.
#check CatLib.ConformalBlocks.coinvariants_quotient
#check CatLib.ConformalBlocks.currentDescent_sub

-- On a logarithmic chart, the powers of the defining ideal give Lie
-- submodules. At a Noetherian local stalk, freeness of a finite module
-- can be tested on all thickenings.
#check CatLib.ConformalBlocks.thickeningRelations
#check CatLib.ConformalBlocks.regularAction_specialFiber
#check CatLib.free_of_free_thickenings

/-! ## Affine currents and conformal weights -/

-- A symmetric invariant form B on a complex Lie algebra defines a central extension
-- of its Laurent-polynomial loops. Modes m and n contribute `m • B x y` exactly at `m + n = 0`.
#check CatLib.LieTheory.affinePolynomialCocycle
#check CatLib.LieTheory.AffinePolynomialAlgebra
#check CatLib.LieTheory.affineMode_residue

-- The scalar formulas are `c = k * dim(𝔤) / (k + h∨)` and `Δ = Casimir / (2 * κ)`
-- at nonzero shifted level `κ = k + h∨`. Integer shifts of Δ leave `exp (2πi * Δ)` unchanged.
#check CatLib.LieTheory.sugawaraCharge
#check CatLib.LieTheory.conformalWeight
#check CatLib.LieTheory.twist_independent_of_degree

/-! ## The three-point KZ equation and monodromy -/

-- On `0 < t < 1` the solution predicate imposes
-- `κ • f' = (1/t) • Ω₁₂(f) + (1/(t-1)) • Ω₂₃(f)`.
-- The asymptotic predicate requires `f(t) = t^(λ/κ) • (v + r(t))` with r analytic and `r(0) = 0`.
#check CatLib.ConformalBlocks.IsThreePointKZSolution
#check CatLib.ConformalBlocks.HasKZAsymptotic

-- For `κ ∈ ℂ` outside ℚ and rational r,s, the difference `r/κ - s/κ` is never a nonzero integer.
#check CatLib.ConformalBlocks.rationalResidues_nonresonant

-- In a resonant example with `z = exp w`, one turn changes `w * exp w` by `2πi * z`.
-- The scalar multiplier `exp (πi * a)` determines a modulo `2ℤ`.
#check CatLib.ConformalBlocks.resonantLogSolution_turn
#check CatLib.ConformalBlocks.resonantLogSolution_changes
#check CatLib.ConformalBlocks.chargeMultiplier_eq_iff
#check CatLib.ConformalBlocks.exists_chargeMultiplier_iff
#check CatLib.ConformalBlocks.logHorizontal_turn

/-! ## Surface blocks and sewing -/

-- A dual label at infinity identifies the genus-zero block with Hom(W,Y).
#check CatLib.ModularFunctor.blockWithDualAtInfinity

-- In any monoidal category, g copies of a chosen handle H precede the ordered labels
-- in `Hom(𝟙, H ⊗ ⋯ ⊗ H ⊗ X₁ ⊗ ⋯ ⊗ Xₙ ⊗ 𝟙)`.
#check CatLib.ModularFunctor.surfaceBlock

-- In a modular category the dimension is computed by the handle formula.
-- On a closed surface this is the sum of the normalized vacuum entries to power 2 − 2g.
#check CatLib.ModularFunctor.surfaceBlock_verlinde
#check CatLib.ModularFunctor.closedSurface_verlinde

-- Cutting two handles commutes. Separating sewing intertwines the
-- associativity, braiding and twist moves on the channel spaces.
#check CatLib.ModularFunctor.cutHandle
#check CatLib.ModularFunctor.cutHandle_commute
#check CatLib.ModularFunctor.sewSeparating
#check CatLib.ModularFunctor.sewSeparating_natural
#check CatLib.ModularFunctor.channelMove_pentagon
#check CatLib.ModularFunctor.channelMove_hexagon
#check CatLib.ModularFunctor.channelMove_hexagon_reverse
#check CatLib.ModularFunctor.channelMove_twist
#check CatLib.ModularFunctor.boundaryBlock_multilinear
#check CatLib.ModularFunctor.boundaryCut
#check CatLib.ModularFunctor.boundarySew
#check CatLib.ModularFunctor.boundaryOpen_exchange
#check CatLib.ModularFunctor.framedSphere
#check CatLib.ModularFunctor.framedSphere_path
#check CatLib.ModularFunctor.framedSphere_braid
#check CatLib.ModularFunctor.framedSphere_turn
#check CatLib.ModularFunctor.framedSphere_outerTwist
#check CatLib.ModularFunctor.framedSphere_sew
#check CatLib.ModularFunctor.sphereNormalization

-- The vacuum matrix of the coend exchange and the closed torus relations.
-- Modular nondegeneracy is equivalent to existence of a handle exchange.
#check CatLib.ModularFunctor.isModular_iff_handleExchange
#check CatLib.ModularFunctor.puncturedExchange_vacuum
#check CatLib.ModularFunctor.loopBend_pairing
#check CatLib.ModularFunctor.punctureS_apply
#check CatLib.ModularFunctor.wordS_single
#check CatLib.ModularFunctor.wordS_natural
#check CatLib.ModularFunctor.exists_wordS
#check CatLib.ModularFunctor.closedExchange_representation
#check CatLib.ModularFunctor.closedExchange_relations
#check CatLib.ModularFunctor.closedExchange_weighted
#check CatLib.ModularFunctor.isModular_iff_torusProbes

-- Dimension of a finite sewing decomposition.
#check CatLib.ModularFunctor.sewing_finrank

-- A boundary reparameterization extending over one piece yields homeomorphic pushouts.
#check CatLib.ModularFunctor.gluingHomeomorph

/-! ## Torus relations and normalization factors -/

-- The standard matrices in `SL(2,ℤ)` satisfy `S⁴ = 1` and `(S*T)³ = S²`.
-- The cubic relation alone implies `Commute (S^2) T` in any group.
#check CatLib.ModularFunctor.standardTorusRelations
#check CatLib.ModularFunctor.square_commutes_of_torus_relation

-- For a section σ of an extension by ℤ, if the generator acts by κ then
-- `ρ (σ (g*h)) = κ^m * ρ (σ g) * ρ (σ h)` for some integer m.
#check CatLib.ModularFunctor.liftedProduct_centralCharge

-- The surgery scalar `D^(-n-1) * value * a^σ` gains a factor D under split union.
-- In the Heegaard normalization, `D * s₀₀ = 1` cancels the effect of adding one handle.
#check CatLib.ModularFunctor.surgeryScalar
#check CatLib.ModularFunctor.surgeryScalar_split
#check CatLib.ModularFunctor.stabilization_scalar

-- Conjugate reductions at twelve times the twist level have the same
-- uncorrected trace in every linear lift of the torus action.
#check CatLib.FusionCenter.ribbon_linearLift_trace_eq

/-! ## Linking matrices and cyclic colour sums -/

-- A symmetric presentation has a unique nonsingular pairing on its torsion subgroup.
#check Matrix.Presents.existsUnique_linkingPairing
#check Matrix.PresentsLinkingPairing.symm
#check Matrix.PresentsLinkingPairing.nondegenerate
#check Matrix.Presents.finrank_eq_nullity

-- A unimodular summand contributes one. Free rank and torsion pairing determine the sum.
#check CatLib.IntegralForm.exists_stable_diagonal_of_unimodular
#check CatLib.ModularFunctor.linkingGaussSum_of_isUnit_det
#check CatLib.ModularFunctor.linkingGaussSum_eq_of_torsion
#check CatLib.ModularFunctor.linkingGaussSum_eq_of_isometry

-- The cyclic ribbon model computes the sum on the presentation matrix.
-- The normalized scalar and the Gauss sum agree for a finite presented group.
#check CatLib.ModularFunctor.CyclicSurgery.modular_of_labels
#check CatLib.ModularFunctor.CyclicSurgery.pointedColourSum_eq
#check CatLib.ModularFunctor.CyclicSurgery.linkingGaussSum_of_presentation
#check CatLib.ModularFunctor.CyclicSurgery.linkingGaussSum_of_finite
#check CatLib.ModularFunctor.CyclicSurgery.normalizedScalar_eq_of_isometry

-- At level three the self-pairing detects vanishing. Nonzero values have
-- a prescribed modulus, and reciprocity gives the full phase on the torsion group.
#check Matrix.Presents.zmodHomEquiv
#check CatLib.IntegralForm.sum_parityWeight
#check CatLib.ModularFunctor.CyclicSurgery.levelThree_eq_zero_iff_self
#check CatLib.ModularFunctor.CyclicSurgery.levelThree_nonzero
#check CatLib.ModularFunctor.CyclicSurgery.levelThree_eq_linking
#check CatLib.ModularFunctor.CyclicSurgery.levelThree_eq_exp_sum

-- Projectively dense gluings and filling along slopes
#check CatLib.ModularFunctor.closure_norm_heegaardValue_of_projective
#check CatLib.ModularFunctor.fillTori_norm_sq_le
#check CatLib.ModularFunctor.fillTori_sameSlope
#check CatLib.ModularFunctor.existsUnique_fillTori_norm_sq

/-! ## Graded Gauss sums and characteristic sublinks -/

#check CatLib.FusionGrading.characterLift_braiding
#check CatLib.FusionGrading.characterLift_unique
#check CatLib.FusionGrading.characterObject_neutral
#check CatLib.monodromyParity.existsUnique_sign
#check CatLib.monodromyParity.character_twist
#check Matrix.Presents.homEquiv
#check CatLib.ModularFunctor.GradedSurgery.exists_characteristic_sublink
#check CatLib.ModularFunctor.GradedSurgery.characteristicEquiv
#check CatLib.ModularFunctor.GradedSurgery.gaussSector_factors
#check CatLib.ModularFunctor.GradedSurgery.graded_blowup
#check CatLib.ModularFunctor.GradedSurgery.pointed_decomposition_of_presentation
#check CatLib.ModularFunctor.GradedSurgery.cohomological_decomposition
#check CatLib.ModularFunctor.GradedSurgery.sign_decomposition

-- Integral presentations with isometric torsion pairings and equal free
-- ranks admit a matching of characteristic degrees preserving the scalar.
#check Matrix.PresentsLinkingPairing.stable_congruence
#check CatLib.ModularFunctor.GradedSurgery.surgerySector_congruence
#check CatLib.ModularFunctor.GradedSurgery.surgerySector_stabilization
#check CatLib.ModularFunctor.GradedSurgery.match_of_pointed_isometry
#check CatLib.ModularFunctor.GradedSurgery.match_spin_of_isometry

/-! ## Cyclotomic interpolation

A compatible family of integral polynomial approximations gives a unique
element of the Habiro ring. Its values and Taylor expansions use the same
Laurent coefficients. The `sl₂` specialization uses the Racah convention.
A geometric construction of those approximations is a separate input.
-/

#check CatLib.HabiroRing.existsUnique_eval_iff
#check CatLib.HabiroRing.isIntegral_eval
#check CatLib.HabiroRing.exists_cyclotomic_expansion
#check CatLib.HabiroRing.convergesAtPrime_iff
#check CatLib.HabiroRing.eq_taylor_of_convergesAtPrime
#check CatLib.HabiroRing.taylor_injective
#check CatLib.HabiroRing.map_taylor_one_injective
#check CatLib.HabiroRing.seriesValue_injective
#check CatLib.HabiroRing.expand_injective
#check CatLib.SlTwo.eq_of_eval_qPhase_eq
#check CatLib.SlTwo.existsUnique_eval_qFactorial

/-! ## Infinite projective order

On an invariant block a scalar power would force a bound on every conjugate
of the normalized trace. Disk pairings certify the independence of the states.
The reduced Burau action realizes the two obstruction words explicitly.
-/

#check Matrix.norm_trace_pow_le_of_scalar_pow
#check Matrix.scalar_pow_quotient
#check CatLib.pow_ne_smul_one_of_trace_eq
#check CatLib.pow_ne_smul_one_of_trace_sq_eq_ten
#check CatLib.ProjectiveRep.conjugation_pow_eq_one_iff
#check CatLib.ProjectiveRep.OnBlock.infinite_image
#check CatLib.SlTwo.DiskTwists.infinite_image_of_quotient_twists
#check CatLib.SlTwo.DiskTwists.infinite_image_of_two_pairings
#check CatLib.SlTwo.DiskTwists.infinite_image_of_three_pairings
#check CatLib.ArtinBraid.Burau.infinite_order_three
#check CatLib.ArtinBraid.Burau.infinite_order_four
#check CatLib.ArtinBraid.Burau.infinite_image_of_parameter

/-! ## Finite projective images at small parameters

The congruence criterion handles unbounded powers in the norms of closing
brackets. The geometric construction of the closing forms is an input.
-/

#check CatLib.CyclotomicMean.finite_of_conjugates_le
#check CatLib.norm_sq_eq_of_pow_congruent
#check MonoidHom.finite_range_of_local_coefficients
#check MonoidHom.finite_range_of_cyclotomic_norm_sq_pow
#check LinearEquiv.finite_of_cyclotomic_norm_sq_le
#check CatLib.HabiroRing.norm_sq_eval_eq_int
#check CatLib.HabiroRing.norm_sq_laurent_eq_int
#check CatLib.ProjectiveRep.conjugation_eq_one_of_finrank_le_one
#check CatLib.ProjectiveRep.finite_image_of_cyclotomic_norm_sq_le
#check CatLib.ProjectiveRep.finite_image_of_cyclotomic_norm_sq_pow
#check CatLib.SlTwo.finite_image_of_small_brackets

/-! ## Four punctures

In Birman's presentation the two outer half-twists agree projectively.
The matrix obstruction at i is hyperbolicity on torus homology.
-/

#check Complex.exists_isPrimitiveRoot_near_I
#check Matrix.eventually_pow_ne_scalar
#check CatLib.ArtinBraid.Burau.matrix_aut
#check CatLib.ArtinBraid.Burau.matrix_I_trace_det
#check CatLib.ArtinBraid.Burau.eventually_infinite_order_of_hyperbolic
#check CatLib.SlTwo.FourPunctures.quantum_ofBraid
#check CatLib.SlTwo.FourPunctures.bracket_crossing
#check CatLib.SlTwo.FourPunctures.amu

/-! ## Cyclic expansions and projective order

Averaging over Galois conjugates recovers the Laurent polynomial. A lower
bound on generic lattice rank then forces infinite projective order for a
word with nonzero nonunit trace polynomial. The word, its action and the
rank certificate are inputs.
-/

#check CatLib.finite_order_trace_basis
#check CatLib.CyclicExpansion.tendsto_average
#check CatLib.CyclicExpansion.unique
#check CatLib.CyclicExpansion.exists_eigenMass
#check CatLib.CyclicExpansion.exists_rank_gap
#check CatLib.BandedFamily.HasRankDensity.eventually_le_finrank_range
#check CatLib.CyclicExpansion.sum_abs_coeff_add_density_le
#check CatLib.CyclicExpansion.rank_density_of_limit
#check CatLib.ProjectiveRep.exists_infinite_order_test
#check CatLib.ProjectiveRep.eventually_infinite_image
#check CatLib.ProjectiveRep.eventually_infinite_order_of_banded_word

/-! ## Paired SU(2) paths and periodic kernels

The paired-path count gives the categorical surface rank. The interior
lattice estimate and an axis pairing reduce the asymptotic criterion to
conditions on the limiting tensors and the quantum action.
-/

#check CatLib.SlTwo.petalMultiplicity_eq_card_colourPaths
#check CatLib.SlTwo.SU2.handleMatrix_pow_apply
#check CatLib.SlTwo.SU2.finrank_surfaceObject
#check CatLib.SlTwo.SU2.finrank_closed_surface
#check CatLib.SlTwo.Comb.eventually_lattice_level
#check CatLib.SlTwo.Comb.exists_cubes
#check CatLib.SlTwo.Comb.rank_density_of_periodic_kernel
#check CatLib.transcendental_trace_genericRotations
#check CatLib.rotationAxis_detects
#check CatLib.SlTwo.Comb.DetectsPeriodicKernel.of_rotationAxis
#check CatLib.SlTwo.Comb.eventually_infinite_order

/-! ## Irreducibility at odd prime parameters

The curve operators satisfy two Chebyshev relations and generate the
endomorphism algebra. A lift of a twist is fixed up to scalar by the
effect of conjugating these operators, and recovers its curve at primes.
-/

#check CatLib.SlTwo.Bracket.twistValue_casimir
#check CatLib.SlTwo.Bracket.chebyshev_loopEigen
#check CatLib.SlTwo.Bracket.aeval_oddTwistPolynomial_pow
#check CatLib.SlTwo.Bracket.aeval_oddTwistPolynomial_mul
#check CatLib.SlTwo.Bracket.injOn_twistValue
#check CatLib.SlTwo.Bracket.exists_aeval_oddTwistPolynomial
#check CatLib.ProjectiveRep.eq_smul_of_intertwines
#check CatLib.SlTwo.Bracket.irreducible_of_curve_relations

/-! ## Asymptotic faithfulness

The SU(2) torus representation detects every noncentral element at all
large levels, uniformly in the primitive root. The general specialization
criterion uses equivariance, separated pairings and a classical kernel.
-/

#check CatLib.CongruenceProjection.translation_order_dvd
#check CatLib.FusionCenter.ribbon_projective_detects
#check CatLib.SlTwo.SU2.translation_order
#check CatLib.SlTwo.SU2.torusAt_translation
#check CatLib.SlTwo.SU2.torusAt_kernel
#check CatLib.SlTwo.SU2.torusAt_eventually
#check CatLib.SlTwo.SU2.torusAt_common_kernel
#check Module.End.eq_one_of_finite_order_congruent
#check CatLib.ProjectiveRep.HasSeparatedPairings.kernel_iff
#check CatLib.ProjectiveRep.HasSeparatedPairings.asymptotic_faithfulness
#check CatLib.ProjectiveRep.HasSeparatedPairings.eventually_detected_local

/-! ## Fusion and Hopf-link operators

The two families on the simple labels generate every matrix. Their
intertwining equations specify the projective modular action. For
SU(2) at positive level, the fundamental weight suffices.
-/

#check Matrix.ProjGenLinGroup.onOperators_iff
#check Matrix.ProjGenLinGroup.onOperators_injective
#check CatLib.FusionCenter.fusion_vacuum_fusion
#check CatLib.FusionCenter.hopf_diagonal_sum
#check CatLib.FusionCenter.adjoin_fusionOperators
#check CatLib.FusionCenter.ribbonProjectiveRepresentationOver_iff_intertwines
#check CatLib.FusionCenter.adjoin_fusion_pair
#check CatLib.SlTwo.SU2.adjoin_fundamental
#check CatLib.SlTwo.SU2.torusAction_iff_intertwines
#check CatLib.SlTwo.SU2.torusAt_iff_intertwines

/-! ## Handle bases and odd-order parameters

The coevaluations give a basis of the one-handle block. They diagonalize
the meridian and every probe. For the even part at odd level the largest
even probe separates all labels at any primitive odd-order parameter.
-/

#check CatLib.ModularFunctor.handleBasis_apply
#check CatLib.ModularFunctor.handleBasis_vacuum
#check CatLib.ModularFunctor.handleBasis_meridian
#check CatLib.ModularFunctor.handleBasis_encircling
#check CatLib.ModularFunctor.vacuumTorusCoordinates_encircling
#check CatLib.ModularFunctor.conjugate_handle_basis
#check CatLib.SlTwo.SU2.even_modular
#check CatLib.SlTwo.SU2.even_last_ratio
#check CatLib.SlTwo.SU2.even_loopEigen_inj
#check CatLib.SlTwo.SU2.exists_even_handle_basis
