/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:18:06 +08:00
-/
module

public import CatLib.LieTheory.DrinfeldKohno.Finite
public import CatLib.LieTheory.DrinfeldKohno.KZ
public import CatLib.LieTheory.HighestWeight.AdamsTrace

public import CatLib.LieTheory.EnvelopingAlgebra.Casimir
public import CatLib.LieTheory.DerivedNilpotent
public import CatLib.LieTheory.EnvelopingAlgebra.Commutator
public import CatLib.LieTheory.EnvelopingAlgebra.Factorization
public import CatLib.LieTheory.EnvelopingAlgebra.PrincipalSymbol
public import CatLib.LieTheory.LocallyNilpotentGenerators
public import CatLib.LieTheory.EnvelopingAlgebra.SplitCasimir
public import CatLib.LieTheory.HighestWeight.BGG
public import CatLib.LieTheory.HighestWeight.CharacterOperations
public import CatLib.LieTheory.HighestWeight.IntegrablePart
public import CatLib.LieTheory.HighestWeight.FiniteIntegrable
public import CatLib.LieTheory.HighestWeight.CasimirShift
public import CatLib.LieTheory.HighestWeight.WeightBasisCharacters
public import CatLib.LieTheory.HighestWeight.WeightReflection
public import CatLib.LieTheory.RootSystem.ChamberGalleries
public import CatLib.LieTheory.DetectingCasimir
public import CatLib.RepresentationTheory.CharacterNorm
public import CatLib.RepresentationTheory.SchurBlocks
public import CatLib.RepresentationTheory.MatrixCoefficientIndependence
public import CatLib.LieTheory.InvariantFlag
public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import CatLib.LieTheory.KillingSign
public import CatLib.LieTheory.LieGroups
public import CatLib.LieTheory.ClosedImage
public import CatLib.LieTheory.CoordinateRotations
public import CatLib.LieTheory.RealLine
public import CatLib.LieTheory.RightBracket
public import CatLib.LieTheory.OneParameter
public import CatLib.LieTheory.PerfectSpecialLinear
public import CatLib.LieTheory.RegularLocus
public import CatLib.LieTheory.RootSystem.ChamberOrbit
public import CatLib.LieTheory.SimpleSlTwo
public import CatLib.LieTheory.SurjectiveDifferential
public import CatLib.LieTheory.Reductive
public import CatLib.LieTheory.RootSystem.Chambers
public import CatLib.LieTheory.RootSystem.Classical
public import CatLib.LieTheory.Semisimple
public import CatLib.LieTheory.TraceCriterion
public import CatLib.Models.FiniteGroupRepresentations
public import CatLib.RepresentationTheory.ClassOperators
public import CatLib.RepresentationTheory.CompactAveraging
public import CatLib.RepresentationTheory.ProjectiveRightAction
public import CatLib.RepresentationTheory.Unitary

/-! # Lie theory and representations -/

/-! ## Lie groups and infinitesimal actions -/

-- A left-invariant vector field on a Lie group is determined by its value at `1`.
#check CatLib.LieTheory.leftInvariantField_eq_extension

-- For a real square matrix X, `exp ((s+t) • X) = exp (s • X) * exp (t • X)`.
#check CatLib.LieTheory.matrix_exp_add_time

-- A surjective differential at the identity implies surjectivity for a
-- connected target. A differentiable one-parameter group in a Banach
-- algebra is determined by its derivative at zero.
#check CatLib.LieTheory.surjective_of_surjective_mfderiv_one
#check CatLib.LieTheory.oneParameter_eq_exp

-- Inversion exchanges left and right translations. The right-invariant bracket changes sign.
#check CatLib.LieTheory.inversion_pullback
#check CatLib.LieTheory.rightInvariant_bracket
#check CatLib.LieTheory.abelian_tangent

-- Covering kernels, closed immersions and the coset description of homogeneous spaces.
#check CatLib.LieTheory.covering_kernel
#check CatLib.LieTheory.closed_immersion_isSmoothEmbedding
#check CatLib.LieTheory.homogeneous_cosets

-- Exponentiate a rotation generator and recover invariant subspaces of a
-- one-parameter representation from its derivative.
#check CatLib.LieTheory.rotation_exp
#check CatLib.LieTheory.coordinate_rotations
#check CatLib.LieTheory.RealLine.intertwines_iff
#check CatLib.LieTheory.RealLine.invariantOrder
#check CatLib.LieTheory.RealLine.completely_reducible_iff
#check CatLib.LieTheory.RealLine.irreducible_iff

/-! ## Solvable actions and matrix Lie algebras -/

-- In finite dimension over an algebraically closed field of characteristic
-- zero, solvability gives a simultaneous upper triangular basis. It is
-- equivalent to nilpotence of the derived algebra.
#check CatLib.LieTheory.exists_upperTriangular_basis
#check CatLib.LieTheory.exists_ideal_flag_basis
#check CatLib.LieTheory.isSolvable_iff_isNilpotent_derived

-- The matrix-unit argument works in characteristic zero over both ℝ and ℂ.
-- In rank one the adjoint action over ℂ is irreducible.
#check CatLib.LieTheory.specialLinear_perfect
#check CatLib.LieTheory.mem_matrix_derived_iff_trace_zero_charZero
#check CatLib.LieTheory.slTwo_adjoint_irreducible

/-! ## Semisimplicity and enveloping algebras -/

-- Over a field of characteristic zero, a nondegenerate representation
-- trace form forces reductivity. The Killing orthogonal of [L,L] equals
-- the solvable radical, giving both directions of Cartan's criterion.
#check CatLib.LieTheory.hasCentralRadical_of_nondegenerate_traceForm
#check CatLib.LieTheory.radical_eq_killingCompl_derived
#check CatLib.LieTheory.isSolvable_iff_killingForm_apply_lie_eq_zero

-- For finite-dimensional Lie algebras over fields of characteristic zero,
-- semisimplicity is equivalent to nondegeneracy of the Killing form and
-- is preserved and reflected by field extension `L ↦ A ⊗[K] L`.
#check CatLib.LieTheory.semisimple_iff_killing_nondegenerate
#check CatLib.LieTheory.semisimple_baseChange_iff

-- If the field is also algebraically closed and L is semisimple,
-- each regular `x : L` lies in a unique Cartan subalgebra.
#check CatLib.LieTheory.regular_existsUnique_cartan
#check CatLib.LieTheory.regularLocus_topology

-- The radical quotient has trivial radical. In characteristic zero, Weyl's
-- theorem and the first Whitehead lemma apply to finite-dimensional modules
-- over a finite-dimensional semisimple Lie algebra.
#check CatLib.LieTheory.quotient_radical_hasTrivialRadical
#check CatLib.LieTheory.weyl_complete_reducibility
#check CatLib.LieTheory.firstWhiteheadLemma

-- A reductive Lie algebra splits as the center plus a semisimple ideal.
-- A real Lie algebra with positive definite Killing form is zero.
#check CatLib.LieTheory.exists_semisimple_complement_center
#check CatLib.LieTheory.subsingleton_of_posDef_killingForm

-- In any characteristic, ordered monomials of degree at most p give a
-- basis of the pth filtered piece for a finite basis of L. For complementary
-- subalgebras A and B, multiplication identifies U(A) ⊗ U(B) with U(L).
#check CatLib.LieTheory.lie_mem_envelopingFiltration
#check CatLib.LieTheory.enveloping_product_classes_commute
#check CatLib.LieTheory.filteredPBW
#check CatLib.LieTheory.envelopingFactorization

-- On successive filtration quotients the principal symbol gives a
-- multiplicative equivalence with the homogeneous pieces of Sym(L).
#check CatLib.LieTheory.PBW.gradedEquiv
#check CatLib.LieTheory.PBW.symbol_word
#check CatLib.LieTheory.PBW.symbol_mul
#check CatLib.LieTheory.PBW.noZeroDivisors

-- In characteristic zero, local nilpotence on Lie generators suffices to
-- make a finitely generated module finite-dimensional when L is finite-dimensional.
#check CatLib.LieTheory.finiteDimensional_of_locallyNilpotent_generators

-- For a finite basis and a nondegenerate form B, the Casimir `∑ i, eᵢ * eⁱ`
-- is basis independent. Invariance of B makes it central in `U(L)`.
#check CatLib.LieTheory.casimirOfBasis_eq
#check CatLib.LieTheory.casimirOfBasis_mem_center
#check CatLib.LieTheory.casimirOfBasis_act_shiftedNorm
#check CatLib.LieTheory.exists_detecting_central_element

-- The split Casimir satisfies the infinitesimal braid relation in U(L)⊗³.
#check CatLib.LieTheory.splitCasimir_infinitesimal_braid

/-! ## Root systems and Weyl chambers -/

-- For a crystallographic pairing the root lattice lies in the integral weight lattice.
-- For a finite reduced crystallographic pairing over a characteristic-zero domain,
-- each nonsimple positive root splits as `α = β + αᵢ` with β positive and αᵢ simple.
-- The simple reflections generate the Weyl group.
#check CatLib.LieTheory.rootLattice_le_integralWeights
#check CatLib.LieTheory.positiveRoot_eq_positive_add_simple
#check CatLib.LieTheory.closure_simpleReflections_eq_weylGroup

-- In a finite-dimensional real weight space, two regular points share a chamber
-- exactly when their positive coroot evaluations have the same index set.
#check CatLib.LieTheory.weylChamberAt_eq_iff_positiveRoots_eq
#check CatLib.LieTheory.weylGroup_transitive_chambers
#check CatLib.LieTheory.weylGroup_transitive_simpleSystems

-- The Weyl word exchange argument gives minimal length and the
-- unique dominant point, including orbits meeting several walls.
#check CatLib.LieTheory.WeylWord.shortest
#check CatLib.LieTheory.WeylWord.longest
#check CatLib.LieTheory.chamber_gallery
#check CatLib.LieTheory.chamber_wall_count
#check CatLib.LieTheory.unique_dominantIntegral

-- For a finite reduced crystallographic pairing over a field of characteristic
-- zero, the half-sum ρ of positive roots satisfies `⟨ρ, αᵢ∨⟩ = 1` for each simple coroot.
#check CatLib.LieTheory.coroot_weylVector

-- The rank-n coordinate models have `n*(n+1)/2` distinct positive roots in A,
-- `n^2` in B and C, and `n*(n-1)` in D.
#check CatLib.LieTheory.ncard_positiveRootsA
#check CatLib.LieTheory.ncard_positiveRootsBC
#check CatLib.LieTheory.ncard_positiveRootsD

/-! ## Highest weights and characters -/

-- Local finiteness under every simple-root subalgebra cuts out an
-- integrable submodule stable under the entire Lie algebra.
#check CatLib.LieTheory.mem_integrablePart
#check CatLib.LieTheory.isIntegrableFor_integrablePart

-- The weight shift is `⁅L_α,V_μ⁆ ⊆ V_(μ+α)`. For subalgebras H and N, the
-- Verma module imposes `N • v = 0` and `h • v = μ(h) • v` on the class of 1.
#check CatLib.LieTheory.lie_mem_weightSpace_add
#check CatLib.LieTheory.VermaModule

-- A U(L)-linear map from the Verma module is fixed by the image of that class.
-- When the image generates V, the map identifies `M(μ) ⧸ ker(lift)` with V.
#check CatLib.LieTheory.vermaLift_unique
#check CatLib.LieTheory.vermaQuotientEquiv

-- The BGG resolution predicate asks for an exact augmented complex whose degree k
-- sums `M(w • (μ + ρ) - ρ)` over Weyl elements of Coxeter length k.
#check CatLib.LieTheory.HasBGGResolution

-- For finite-dimensional modules over nilpotent H with injective weight evaluation,
-- `[e^μ] ch(V) = dim V_μ` and characters add under finite direct sums.
#check CatLib.LieTheory.formalCharacter_coeff
#check CatLib.LieTheory.formalCharacter_directSum
#check CatLib.LieTheory.formalCharacter_tensor
#check CatLib.LieTheory.formalCharacter_dual
#check CatLib.LieTheory.lowering_bijective_weight
#check CatLib.LieTheory.weyl_weight_multiplicity
#check CatLib.LieTheory.finiteDimensional_of_integrable

-- The general Weyl identity is a predicate. The proved identities below are
-- the rank-one character sum and the type A denominator `∏ i<j, (x i - x j)`.
#check CatLib.LieTheory.HasWeylCharacter
#check CatLib.LieTheory.slTwo_character_identity
#check CatLib.LieTheory.typeA_denominator

/-! ## Group representations -/

-- Averaging the initial Hermitian product makes the action unitary.
#check CatLib.RepresentationTheory.integralTranslatedInner_invariant
#check CatLib.RepresentationTheory.compactRepresentation_semisimple

-- Averaging on Hom computes the multiplicity pairing and implies
-- independence of matrix coefficients across inequivalent irreducibles.
#check CatLib.RepresentationTheory.haar_character_orthogonality
#check CatLib.RepresentationTheory.linearIndependent_matrixCoefficients
#check CatLib.RepresentationTheory.schur_blocks
#check CatLib.RepresentationTheory.integral_character_directSum_multiplicity

-- For finite G and a field k with `(Nat.card G : k) ≠ 0`, every object
-- of `FDRep k G` decomposes as a finite biproduct of simple representations.
#check CatLib.FiniteGroupRepresentations.semisimple

-- For a finite-dimensional irreducible complex representation of finite G,
-- the conjugacy class of x acts in sum by `|Cl(x)| * χ(x) / χ(1)`, and `dim V ∣ |G|`.
#check CatLib.FiniteGroupCharacter.class_operator
#check CatLib.FiniteGroupCharacter.characterDegreeDividesOrder

-- A finite-dimensional unitary complex representation of any group is semisimple.
-- For a projective right action `r_y (r_x v) = α(x,y) • r_(xy) v` on a nonzero
-- vector space over a field, irreducibility means every nonzero orbit spans the space.
#check CatLib.RepresentationTheory.unitaryRepresentation_semisimple
#check CatLib.ProjectiveRightAction.irreducible_iff_span

-- Traces of exponentials and the infinitesimal braid relations
#check LieAlgebra.IsKilling.existsUnique_adamsOperation_trace
#check CatLib.LieTheory.KZ.form_flat
#check CatLib.LieTheory.DrinfeldKohno.gradedPart_finite
