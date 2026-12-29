/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:53:18 +08:00
-/
module

public import CatLib.Modular.HopfLink
public import CatLib.Modular.LevelFourier
public import CatLib.Modular.VerlindePresentation
public import CatLib.ModularFunctor.HandleMeridian
public import CatLib.ModularFunctor.VacuumTorus
public import CatLib.Models.GradedVec.Twist.DoubleTransport
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import CatLib.HopfAlgebra.Quantum.HighestTensorWeight
public import CatLib.TensorCategory.Ribbon.Hierarchy
import CatLib.Models.WZW.AllTypes
import CatLib.Modular.WZW.A1Strings
import CatLib.Modular.WZW.AlcoveRepresentation
import CatLib.Modular.WZW.WallProjection
import CatLib.Modular.WZW.ClosedSemisimple
import CatLib.TensorCategory.Ribbon.FullSubcategory
import CatLib.TensorCategory.Ribbon.Quotient
import CatLib.Modular.AffineCharacters
import CatLib.Modular.WeylDimensionProduct
import CatLib.Models.SlTwo.WeylString
import CatLib.HopfAlgebra.FiniteModuleRep.Ribbon
import CatLib.Modular.ProjectiveActionOver
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import CatLib.RepresentationTheory.DoubleCharacters
public import CatLib.LinearAlgebra.MonomialRelations
public import CatLib.Models.SlTwo.LevelTwo
public import CatLib.TensorCategory.Ribbon.NegligibleIdeal
public import CatLib.Modular.Verlinde
import CatLib.TensorCategory.Pivotal.ProjectedUnit
import CatLib.Modular.ComplexHopfLink
import CatLib.Modular.EncirclingProjector
import CatLib.Modular.OrientedVerlinde
import CatLib.Models.SlTwo.SU2
import CatLib.ModularFunctor.HandleBlocks
import CatLib.Models.GradedVec.Twist.DoubleTMatrix
import CatLib.Models.GradedVec.Twist.DoubleGauss
import CatLib.Models.VerlindeTwo.QuantumQuotient
import CatLib.Models.SlTwo.QuantumRibbon
import CatLib.Models.FiniteGroupRepresentations
import CatLib.Models.Ising
import Mathlib.Algebra.Group.AddChar
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # Chapter 3. Modular Tensor Categories -/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ModularDatum CatLib.RepresentationTheory
open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib
section Chapter03

/-! ## 3.1. Modular tensor categories -/

-- (3.1.1–3) · pp. 47–48. The first loop of BK's Hopf link is dualized relative to
-- EGNO's parallel-strand trace. Thus s̃ᵢⱼ = S_EGNO(i*,j). Expanding the balancing identity,
-- s̃ᵢⱼ = ∑ₖ Nᵢ*ⱼᵏ θₖdₖ/(θᵢθⱼ). It is symmetric, unchanged by dualizing both colors,
-- and s̃ᵢ₀=dᵢ. A based-ring dual label in EGNO requires the split finite fusion assumptions.
#check hopfLinkMatrix
#check RibbonStructure.sMatrix
#check FusionCenter.sMatrix_balancing_sum_over
#check FusionCenter.hopfLinkMatrix_eq_conj
#check FusionCenter.hopfLinkMatrix_transpose
#check FusionCenter.hopfLink_vacuum

-- Definition 3.1.1 · p. 48. The simple-label set is finite and s̃ is invertible.
-- Row permutation leaves this test unchanged. EGNO's Ising category is a checked example.
#check ModularTensorCategory
#check RibbonStructure.IsModular
#check hopfLinkMatrix_isUnit_iff
#check Ising.modular

-- Reversing BK's first loop replaces i by its dual in the parallel-strand S-matrix.
example (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [M : ModularTensorCategory k C] (i j : SimpleClass C) :
    hopfLinkMatrix k M.ribbon i j = M.ribbon.sMatrix k (fusionDualClass k i) j := rfl

-- Remark 3.1.2 · p. 48. A symmetric braiding gives s̃ᵢⱼ=dᵢdⱼ, a rank-one matrix.
-- Hence a symmetric category with at least two simple classes fails the modularity test.

-- Remarks 3.1.3 and (3.1.4) · p. 48. The book assumes split semisimplicity. The torus
-- mapping class group motivates “modular”; higher genera recur in Chapter 4. An
-- uncolored closed strand means the sum over colors j with coefficients dⱼ.

-- Lemma 3.1.4 · pp. 48–49. A j-loop encircling a simple strand evaluates
-- to (s̃ᵢⱼ/dᵢ) id. BK's orientation leaves the representative of i* open.
#check FusionCenter.simple_encircling
#check FusionCenter.hopfLink_encircling

-- Lemma 3.1.5 · p. 49. With p±=∑ θⱼ^±¹dⱼ², the twisted, dimension-weighted
-- loop acts by p±θᵢ^∓¹. Over ℂ conjugation supplies the negative identity
-- even before modularity. In the modular case both signs work over k.
#check FusionCenter.positive_encircling
#check FusionCenter.negative_encircling_complex
#check FusionCenter.negative_encircling

-- Corollary 3.1.6 · p. 50. Naturality extends the positive identity to all
-- objects. For Vᵢ⊗Vₖ, balancing expands the inverse twist into two inverse
-- twists and the inverse double crossing.
#check FusionCenter.weightedEncircling_naturality
#check FusionCenter.positive_encircling_obj
#check BraidingTwist.tensor

-- Theorem 3.1.7 · pp. 50–51. t=diag(θᵢ), cᵢⱼ=δᵢ,ⱼ*. Then (s̃t)³=p⁺s̃²,
-- (s̃t⁻¹)³=p⁻s̃²c, c²=1, and c commutes with s̃ and t. If s̃ is invertible, s̃²=p⁺p⁻c.
-- The complex cubic identities hold even when s̃ is singular. The algebraic
-- proofs over an arbitrary algebraically closed field use modularity.
#check FusionCenter.dualLabelMatrix_sq
#check FusionCenter.dualLabelMatrix_twist
#check FusionCenter.dualLabelMatrix_hopfLink_complex
#check FusionCenter.hopfLink_twist_cube_complex
#check FusionCenter.hopfLink_inverseTwist_cube_complex
#check FusionCenter.hopfLinkMatrix_square_gauss
#check FusionCenter.hopfLink_twist_cube
#check FusionCenter.hopfLink_inverseTwist_cube

-- Corollary 3.1.8 and (3.1.15–18) · pp. 51–52.
-- p⁺,p⁻ ≠ 0. Choose compatible D²=p⁺p⁻ and ζ⁶=p⁺/p⁻. For s=s̃/D, s²=c,
-- s⁴=1 and (st)³=ζ³s², giving the projective modular action.
#check FusionCenter.positive_mul_negativeGaussSum
#check FusionCenter.ribbonGlobalDimension_ne_zero_over
#check FusionCenter.normalized_hopfLink_relations

-- Remark 3.1.9 · p. 52. Dividing t by ζ lifts these relations to the ordinary
-- SL₂(ℤ) presentation, after extension of the scalar field when necessary.
#check FusionCenter.exists_oriented_modular_representation

-- Remark 3.1.10 · p. 52. For real D the normalized s and t are unitary
-- over ℂ. The proof uses conjugation of the Hopf-link characters.
#check FusionCenter.normalized_hopfLink_adjoint_mul
#check FusionCenter.twist_adjoint_mul

-- Corollary 3.1.11 · p. 52. The dimension-weighted loop about a simple i-strand
-- gives D²δᵢ₀ id. A free such loop gives D²=∑ dᵢ². Encircling oppositely
-- directed i,j strands gives zero unless i=j, when it is D²/dᵢ times cup after cap.
-- In particular D=1/s₀₀.
#check FusionCenter.dimension_encircling
#check FusionCenter.dimension_encircling_pair_ne
#check FusionCenter.dimension_encircling_pair
#check globalDimension_mul_inverseVacuum

-- Theorem 3.1.12 · p. 53. CatLib puts the scalar factor first in the tensor product.
-- Evaluating a loop colored by xⱼ on a simple i-strand sends the fusion algebra
-- K₀(C)⊗k isomorphically to functions I→k. Its value is sⱼᵢ/s₀ᵢ; multiplication on
-- functions is pointwise. Over characteristic zero the integral row ring
-- also supplies the basis of a modular datum.
#check FusionCenter.hopfLinkEquiv
#check FusionCenter.hopfLinkEquiv_entry
#check FusionCenter.modularDatumOfRibbon
#check FusionCenter.categorificationOfRibbon

-- Proposition 3.1.13 · p. 54. For (Nᵢ)ₐᵦ=Nᵢᵦᵃ, conjugation by s diagonalizes Nᵢ,
-- with diagonal entries sᵢₐ/s₀ₐ. In the simple basis s exchanges fusion multiplication
-- and convolution xᵢ*xⱼ=δᵢⱼxᵢ/s₀ᵢ. The second check uses the book's orientation.
#check fusionMatrix_conjugation
#check FusionCenter.hopfLink_fusion_conjugation

-- Theorem 3.1.14 · p. 54. Verlinde's sum ∑ᵣ sᵢᵣsⱼᵣsₖ*ᵣ/s₀ᵣ gives Nᵢⱼᵏ.
-- Both normalizations are checked for EGNO's modular datum. Simultaneous dualization
-- in the entries amounts to reindexing the summation by r ↦ r*.
#check verlinde
#check verlinde_normalized
#check FusionCenter.hopfLink_verlinde

-- Definition 3.1.15 · pp. 54–55. H=⊕ᵢ Vᵢ⊗Vᵢ*, dim H=D². The blocks Sᵢⱼ are
-- the open Hopf-link diagrams (3.1.32) weighted by dᵢ/D; T acts diagonally by
-- θⱼ⊗id. C connects the j-summand to j* by (3.1.34), including the negative twist.
#check handleObject
#check CatLib.ModularFunctor.handleCoevaluation
#check CatLib.ModularFunctor.fusionMatrix_handleObject

-- Theorem 3.1.16 · pp. 55–57. Statement only. On H, S²=C, C²=S⁴=θ_H⁻¹ and
-- (ST)³=ζ³ S². The assertion “central in End H” on p. 55 needs restriction:
-- C commutes with S and T. On Hom(𝟙,H), C permutes dual labels, so need not commute
-- with arbitrary endomorphisms of H (e.g. the projector to one of two dual summands).
#check offDiagonal_zero_of_commute_projection
-- The diagonal twist is an automorphism on H itself. Its block formula
-- works with arbitrary source U. The open Hopf-link S is still required.
#check ModularFunctor.handleMeridian
#check ModularFunctor.handleMeridian_channel
#check ModularFunctor.meridian_on_block
-- On the vacuum block, the simple-label matrices satisfy the normalized relations.
#check FusionCenter.normalized_hopfLink_relations

-- Theorem 3.1.17 · p. 57. Statement only for the handle input from 3.1.16.
-- Postcomposition on Hom(U,H), U simple,
-- gives Sᵤ⁴=θᵤ⁻¹ id, Sᵤ²Tᵤ=TᵤSᵤ² and (SᵤTᵤ)³=ζ³Sᵤ², hence a projective action.
-- From 3.1.16, naturality moves the inverse twist to U. Schur's lemma
-- makes it a scalar and the two projective relations give a unique action.
#check ModularFunctor.onBlock
#check ModularFunctor.punctured_torus
#check ModularFunctor.projective_torus
-- Vacuum coordinates identify the actual unmarked block with label space.
#check ModularFunctor.vacuumTorusCoordinates
#check FusionCenter.exists_ribbonProjectiveRepresentation_over
-- Example 3.1.18 · p. 57. For U=𝟙 there is one coevaluation basis vector per simple;
-- S and T on this basis are the normalized s and diagonal t from (3.1.16) and (3.1.8).
#check tensorRightHomEquiv

-- Theorem 3.1.19 (Vafa) · pp. 57–58. All twists and every anomaly satisfying
-- ζ⁶=p⁺/p⁻ are roots of unity. CatLib derives the equations on fusion channels
-- and bounds the order of p⁺/D using the determinant of the modular relations.
#check Vafa.category_equations
#check Vafa.simpleTwist_isOfFinOrder
#check FusionCenter.normalizedGaussSum_pow_eq_one
#check FusionCenter.anomaly_isOfFinOrder
#check torsion_of_monomial_relations

-- Remark 3.1.20 · pp. 58–59. Over ℂ write θᵢ=exp(2πiΔᵢ), ζ=exp(2πic/24).
-- Torsion implies rational conformal dimensions Δᵢ and rational central charge c.

-- Theorem 3.1.21 · p. 59. Each s̃ᵢⱼ/dⱼ is an algebraic integer. EGNO's abstract
-- modular datum supplies a finite integral row ring, so each of its evaluation
-- characters has integral values over ℤ.
#check normalizedEntry_isIntegral
#check FusionCenter.hopfLink_entry_isIntegral

/-! ## 3.2. Example: Quantum double of a finite group -/

-- pp. 59–60. k[G] has group-like basis G; its finite dual kᴳ has orthogonal
-- idempotents δ_g. The double is kᴳ ⋊ k[G] for conjugation, with
-- (δ_g⊗x)(δ_h⊗y) = δ_{g,xhx⁻¹}(δ_g⊗xy) and R=∑ (δ_g⊗1)⊗(1⊗g).
-- A module is a G-graded representation with xV_g ⊆ V_{xgx⁻¹}. Induce an
-- irreducible Z(g)-summand in one fiber to its conjugacy orbit. On p. 60 a
-- cyclic centralizer module need not itself be irreducible; first take a simple summand.
#check MonoidAlgebra.instHopfAlgebra
#check FiniteGroupRepresentations.semisimple

-- (3.2.5–6) · p. 61. The proof uses character orthogonality in each centralizer and
-- |[g]|=|G|/|Z(g)|. Work over a splitting field of characteristic zero for these labels
-- and the scalar character formulas.
#check FDRep.char_orthonormal
#check Subgroup.index_centralizer_eq_ncard

-- Theorem 3.2.1 · pp. 61–62. The double is modular with simples
-- ([g],π) where π is irreducible over Z(g). Duality sends (g,π) to (g⁻¹,π*).
-- The twist is χπ(g)/χπ(1); p⁺=p⁻=|G|. Its normalized s-entry at (g,π),(g′,τ) is
-- ∑ₓ χπ(xg′⁻¹x⁻¹)χτ(x⁻¹g⁻¹x) / (|Z(g)||Z(g′)|), over x with xg′x⁻¹ ∈ Z(g).
-- The center model specializes to cocycle one. Conjugators overcount a flux
-- by its centralizer order, and simultaneous conjugation leaves one transporter.
-- The dual centralizer representation on the inverse flux has the conjugate
-- S-row. Invertibility identifies its categorical simple without a choice of
-- the same conjugacy representative for g and g⁻¹.
#check TwistedGradedVec.centerRibbon_modular
#check TwistedDouble.braidedCenterEquivalence
#check TwistedDouble.centerClassification
#check TwistedDouble.twistScalar_label
#check TwistedGradedVec.centerGaussSums
#check TwistedDouble.orientedS_label
#check doubleCharacterEntry
#check sum_conjugates
#check doubleCharacterEntry_of_flux
#check TwistedDouble.orientedS_transport
#check TwistedDouble.dualAction_irreducible
#check TwistedDouble.dual_inducedCharacter
#check TwistedDouble.dual_fluxClass
#check FDRep.char_dual
-- For abelian G all centralizers are G, giving χπ(g′⁻¹)χτ(g⁻¹)/|G|.
#check doubleCharacterEntry_comm

/-! ## 3.3. Quantum groups at roots of unity -/

-- Theorem 3.3.1 · p. 62. Statement only. For κ∈ℤ₊ set q=exp(πi/(mκ)).
-- Finite-dimensional, weight-decomposed modules over the divided-power specialization
-- form a ribbon category. The grading requires eᵢ⁽ⁿ⁾ and fᵢ⁽ⁿ⁾ to shift weights by ±nαᵢ.
-- EGNO derives ribbon structure from a ribbon element of an ordinary Hopf algebra.
#check QuasitriangularStructure.RibbonElement.toRibbonStructure
-- The n-th powers shift by n times the simple root. Scalar normalization
-- covers divided powers when the quantum factorial is invertible.
#check QuantumGroup.hasWeight_E_pow
#check QuantumGroup.hasWeight_F_pow
#check QuantumGroup.hasWeight_smul
-- In Lusztig's specialization the divided powers themselves have the
-- prescribed shift even at a zero of the quantum factorial. The longest
-- crossing intertwines every divided power and is natural on type-one
-- modules. The ribbon construction restricts to a full subcategory.
#check QuantumGroup.Lusztig.hasWeight_dp
#check QuantumGroup.Lusztig.WeightBasis.shift
#check WZW.DynkinType.weightTensorCategory
#check WZW.DynkinType.weightSphericalCategory
#check WZW.DynkinType.longestAction
#check WZW.DynkinType.LongestAction.swap_dp
#check WZW.DynkinType.LongestAction.natural
#check WZW.DynkinType.LongestAction.ambientRibbonCategory

-- Definition 3.3.2 · pp. 62–63. Specialize the integral submodule generated by
-- the highest weight line in the generic Vλ. Its weight multiplicities are classical.
-- For sl₂ use vᵢ=f⁽ⁱ⁾v₀: K acts by q^(n−2i), evᵢ=[n−i+1]vᵢ₋₁ and fvᵢ=[i+1]vᵢ₊₁.
-- At κ=3, n=3, span(v₁,v₂) is a nonsplit submodule even for the divided-power algebra.
#check quantumInteger

-- Theorem 3.3.4 · p. 63. For q=exp(πi/κ) ≠ ±1, Vₙ is irreducible if n<κ;
-- dim_q(Vₙ)=[n+1] vanishes iff κ∣n+1. The raising and lowering operators connect
-- the distinct weight lines below κ, so an invariant subspace containing one line
-- contains all of them. Tracing the diagonal Cartan generator gives [n+1] for every n.
#check SlTwo.weylString_invariantSubspaces
#check SlTwo.weylString_trace
#check SlTwo.orderOf_weylParameter_sq
#check quantumInteger_eq_zero_iff
-- On the surviving lines of the SU(2)ₖ model (κ=k+2) the ribbon trace
-- is the sine quotient, strictly positive throughout the alcove.
#check SlTwo.SU2.trace_line
#check SlTwo.qdim_eq_div_sin
#check SlTwo.qdim_pos

-- Theorem 3.3.5 · pp. 63–64. Statement only. For κ≥h∨ (in particular the interior
-- levels considered in the text), the Weyl quantum dimension is zero exactly when
-- (λ+ρ,α)=ℓκ for some root α and integer ℓ. It is χλ(q^{2ρ}); the Weyl denominator
-- formula makes this a product of quantum-integer ratios.
-- The form ( , ) gives squared length 2 to long roots, whereas (( , )) uses short roots.
-- In all ranks, given the Weyl identities, swap the two arguments of the
-- alternant and cancel the denominator. At the stated root of unity the
-- result is a sine product. Its zeros are exactly the affine walls if ρ is
-- interior. Identifying the specialized module character remains.
#check quantumDimension_of_weyl
#check weylQuantumProduct_eq_sine
#check weylSineProduct_eq_zero_iff
-- For a rank-one Weyl string the specialized trace and its precise vanishing test are checked.
#check SlTwo.weylString_trace
#check quantumInteger_eq_zero_iff

-- The actual alcove simples satisfy the character formula at the
-- alcove points. On the first affine wall, a module with the cleared
-- formal Weyl character has zero pivotal dimension.
#check WZW.DynkinType.characters
#check WZW.DynkinType.quantum_dimension
#check WZW.DynkinType.pivotalDim_first_wall

-- Theorem 3.3.6 · p. 64. Statement only for the Coxeter presentation and
-- boundary uniqueness. Wᵃ is the Coxeter
-- group generated by finite simple reflections and the reflection in (x,θ)=κ,
-- isomorphic to W⋉κQ∨. The closed shifted fundamental alcove has λ+ρ dominant
-- with (λ+ρ,θ∨)≤κ. For sl₂ it is [−1,κ−1]. The unshifted finite Weyl subgroup is:
#check RootPairing.weylGroup
-- In coordinates divided by κ, TauCeti identifies affine elements by
-- their finite Weyl linear part and coroot translation. The wall
-- reflections generate the group. Every point can be moved into the
-- closed alcove and interior points have unique representatives.
#check RootPairing.mem_affineWeylGroup_iff
#check RootPairing.constVAdd_mem_affineWeylGroup_iff
#check RootPairing.Base.affineSimpleReflection
#check RootPairing.exists_wallWord_eq_inv_of_mem_affineWeylGroup
#check RootPairing.exists_mem_affineWeylGroup_apply_mem_closedFundamentalAlcove
#check RootPairing.eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove
-- For integral labels this is exactly the ρ-shifted open alcove.
#check WZW.DynkinType.shiftedEquiv
#check WZW.DynkinType.affineRelated_unique

-- Lemma 3.3.7 · pp. 64–65. For f in ℂ[P] invariant or anti-invariant
-- under W, f(q^{2μ}) transforms under the affine action by the same sign. Equality of
-- evaluations on all invariant f characterizes membership in the same affine Weyl orbit.
-- Write P as the integral dual of the coroot lattice. For any finite group of
-- isometries of the pairing, test the orbit sums of all monomials. Independence
-- of characters recovers an orbit representative modulo κQ∨, even on a wall.
#check weightExponential_eq_iff
#check evalWeight_affine
#check evalWeight_eq_iff_affineOrbit
-- In type A₁, evaluating the defining character gives twice the cosine;
-- equality of two such values detects a sign change and a full period.
#check SlTwo.fundamentalCharacter_eq_iff_affineOrbit

-- Corollary 3.3.8 · p. 65. The extension δ(q^{2(λ+ρ)})/δ(q^{2ρ})
-- of quantum dimension to all weights is anti-invariant for the shifted affine action.
-- Use the alternating sum for δ with ε the Weyl determinant character.
#check signedWeightSum
#check shiftedDimension_affine
-- In rank one the sine numerator is unchanged by translations through a full period
-- and changes sign under reflection. The denominator stays fixed.
#check SlTwo.extendedQuantumDimension_affine

-- Theorem 3.3.9 · pp. 65–66. Statement only. For dominant λ with (λ+ρ,θ∨)<κ,
-- Vλ is irreducible and its quantum dimension is positive. Linkage restricts any
-- highest weight of a subquotient to the shifted affine Weyl orbit of λ.
-- For all types the product is positive when all shifted positive-root
-- pairings and those of ρ lie strictly between 0 and κ.
#check weylSineProduct_pos
-- In rank one, irreducibility follows on the actual Weyl string; the surviving
-- quantum dimensions are positive throughout the SU(2) alcove.
#check SlTwo.weylString_invariantSubspaces
#check SlTwo.qdim_pos

-- For every finite type the cyclic highest module surjects onto
-- an actual simple representation of positive pivotal dimension.
-- Identifying it with the specialization of the full Weyl lattice remains.
#check WZW.Weight.alcoveProjection_surjective
#check WZW.Weight.simple_alcoveRepresentation
#check WZW.Weight.alcoveRepresentation_iso_iff
#check WZW.Weight.rootValue_mem
#check WZW.Weight.qdim_pos

-- Proposition 3.3.10 · p. 66. Statement only. If λ,μ are in this open alcove, Vλ⊗Vμ
-- splits as a sum of open-alcove Vν with fusion multiplicities, plus Z of quantum
-- dimension zero. Objects of zero quantum dimension in the whole category do not form
-- the ideal used below.
-- Before projection the tensor product splits for total level ≤ k.
-- At positive k the splitting extends through level k+1 with first-wall
-- terms. In type A₁ the wall string has zero dimension. After projection
-- all alcove tensor multiplicities are known without the total-level bound.
#check WZW.Weight.tensor_decomposition
#check WZW.Weight.tensor_decomposition_closed
#check WZW.A1Step.split
#check WZW.A1Step.wall_dimension
#check WZW.quantumModel_verlinde_finrank
-- In the sl₂ quotient each Weyl object has the predicted tensor products.
#check QuantumSL2.Weyl.multiplicity
#check QuantumSL2.Weyl.decomposition
#check VerlindeTwo.Summand.tensorPair
#check VerlindeTwo.Summand.lineDecomposition

-- Definition 3.3.11 · p. 66. A tilting module T and its dual both have finite filtrations
-- by Weyl modules (the book calls these composition series; Weyl factors can be reducible).

-- Examples 3.3.12 · p. 66. For λ in the alcove, Vλ*≅V_{−w₀λ}, hence Vλ is tilting.
-- At sl₂, κ=3 there is a self-dual six-dimensional tilting module extending V₁ by V₃;
-- the short exact sequence does not split.

-- Theorem 3.3.13 (Andersen–Paradowski) · p. 67. Statement only. Tiltings are closed
-- under duals, sums, tensors and summands. Each dominant λ labels a unique indecomposable
-- Tλ with highest weight λ of multiplicity one and other weights lower. In the alcove Tλ=Vλ,
-- outside it dim_q Tλ=0; every tilting module has nonnegative quantum dimension.
-- In the ambient locally finite abelian category every object decomposes
-- into indecomposables. Identifying the tilting summands and proving the
-- stated signs of their quantum dimensions require further arguments.
#check LocallyFinite.finite_length
#check HasFiniteLength.exists_indecomposable_decomposition
-- In rank one irreducibility on the open alcove follows directly from the Weyl
-- generators. At every positive sl₂ level the trace quotient is fusion.
#check SlTwo.weylString_invariantSubspaces
#check QuantumSL2.Weyl.fusionCategory

-- Within the level bound there is complete reducibility, including
-- splitting of self-extensions of the type-one alcove simples. The
-- arguments do not classify tiltings beyond the bound.
#check WZW.Weight.extension_split
#check WZW.DynkinType.LevelBound.simple
#check WZW.DynkinType.LevelBound.decomposition

-- Corollary 3.3.14 · p. 67. Statement only. The full category of tilting modules inherits
-- the ribbon structure; quotients of its objects in the ambient category may fail to be tilting.

-- The inheritance argument applies to any full monoidal subcategory
-- closed under both duals. The actual closure in 3.3.13 and the ambient
-- ribbon assertion in 3.3.1 are still required.
#check FullRibbonSubcategory.rigid
#check FullRibbonSubcategory.ribbon
#check FullRibbonSubcategory.trace

-- Definition 3.3.15 · p. 67. T is negligible when every endomorphism has zero ribbon trace.
#check NegligibleObject

-- Lemma 3.3.16 · p. 67. Statement only.
-- The negligible tiltings are precisely finite
-- sums of Tλ with λ outside the alcove, allowing multiplicities and the empty sum.
-- In a locally finite abelian ribbon category over an algebraically closed
-- field the identity trace detects negligibility for each indecomposable.
#check negligibleObject_iff_trace_id
-- For a finite sum the test must hold on every summand.
#check negligibleObject_biproduct_iff
-- Applying this test to the book's modules requires the classification
-- of indecomposable tiltings and the dimension results in 3.3.13.

-- Every endomorphism of a simple first-wall object with the specified
-- formal character has zero trace. Its image in the quotient vanishes.
#check WZW.DynkinType.LongestAction.trace_first_wall
#check WZW.DynkinType.LongestAction.projected_first_wall

-- Definition 3.3.17 · p. 67. An arrow f is negligible when tr(fg)=0 for every return
-- map g. This includes every arrow to or from a negligible object.
#check NegligibleMorphism
#check negligibleObject_iff_id

-- Lemma 3.3.18 · p. 67. Negligible morphisms form an ideal under composition on
-- either side, duals and tensor products. The object ideal is closed under
-- both duals, tensoring and direct summands, without semisimplicity.
#check NegligibleMorphism.comp
#check NegligibleMorphism.precomp
#check NegligibleMorphism.rightMate
#check NegligibleMorphism.leftMate
#check NegligibleMorphism.tensorRight
#check NegligibleMorphism.tensorLeft
#check NegligibleObject.rightDual
#check NegligibleObject.leftDual
#check NegligibleObject.tensorRight
#check NegligibleObject.tensorLeft
#check NegligibleObject.of_retract

-- Definition 3.3.19 · p. 67. Cⁱⁿᵗ has the same objects as the tilting category, with
-- arrows modulo negligible morphisms. The congruence below constructs this quotient on
-- a linear ribbon category. Negligible objects become zero. CatLib constructs
-- a spherical quotient with nondegenerate trace. Statement only for the general
-- tilting specialization and its abelian ribbon structure. The all-type
-- WZW model takes the full subcategory supported on the alcove inside
-- a trace quotient of quantum group modules (see results/WZW.lean).
#check quotient_eq_iff_negligible
#check isZero_project_iff_negligible
#check PivotalStructure.sphericalQuotient
#check PivotalStructure.sphericalQuotient_nondegenerate
-- The scalar unit and finite Hom spaces descend, and both radicals vanish.
#check CategoryTheory.IsAdditiveSpherical.negligible_quotient
-- The quotient is ribbon whenever the source is ribbon. Scalar traces
-- pass unchanged to the quotient and its trace pairing is nondegenerate.
-- The WZW ambient quotient is semisimple in every finite type.
#check RibbonStructure.ribbonQuotient
#check RibbonStructure.ribbonQuotient_trace_eq_smul_iff
#check RibbonStructure.ribbonQuotient_nondegenerate
#check WZW.DynkinType.LongestAction.projected_semisimple
-- Weight k+1 vanishes and weights 0 through k exhaust the simples.
#check QuantumSL2.Weyl.tensorStable
#check QuantumSL2.Weyl.wall_isZero
#check QuantumSL2.Weyl.exhaustive
-- The three-generator model realizes k = 2.
#check VerlindeTwo.Summand.fusion
#check VerlindeTwo.Summand.rank

-- Theorem 3.3.20 · pp. 67–68. Statement only. The quotient is modular, with simples
-- indexed by the open alcove. The normalized s is the alternating sum
-- ∑_w det(w) q^{2((w(λ+ρ),μ+ρ))} times a common phase divided by √|P/κQ∨|.
-- With the positive exponent printed in (3.3.7), the phase giving the positive
-- sl₂ vacuum entry of Example 3.3.22 is (−i)^|Δ₊|, correcting i^|Δ₊| there.
-- tλλ=q^{((λ,λ+2ρ))}; D=√|P/κQ∨| / ∏_{α>0}2sin(π(α,ρ)/κ);
-- ζ=exp(2πic/24) with c=(κ−h∨)dim(g)/κ.
-- The exponential pairing on the actual period quotient gives the
-- normalized Weyl matrix square and invertibility from the orbit data.
-- Singular rows vanish when a stabilizer reverses sign. WZW.DynkinType.shiftedEquiv
-- identifies the shifted alcove labels. WZW.quantumModel_normalizedS gives the matrix.
#check AlternatingFourier.kernel_eq_zero_of_stabilizer
#check AlternatingFourier.kernel_orthogonality
#check AlternatingFourier.normalizedMatrix_square
#check AlternatingFourier.normalizedMatrix_unitary
#check AlternatingFourier.levelNormalizedMatrix
-- For the alcove-supported quotient the comparisons hold in all
-- finite types. The positive vacuum entry determines the global
-- dimension. The all-type modular relation uses inverse twists.
#check WZW.DynkinType.modular
#check WZW.quantumModel
#check WZW.Model.twist
#check WZW.quantumModel_qdim
#check WZW.quantumModel_normalizedS
#check WZW.quantumModel_labels_charge
#check WZW.DynkinType.globalDimension_mul
#check WZW.DynkinType.modularRelation
#check WZW.DynkinType.anomaly_norm
-- At the principal root and positive level, transport from SU(2) gives
-- a positive modular ribbon structure on the sl₂ quotient.
#check QuantumSL2.Weyl.Principal.isModular
#check QuantumSL2.Weyl.Principal.positive
#check QuantumSL2.Weyl.Principal.twist_simpleObject
-- The SU(2) recoupling realization gives the actual ribbon S and twists at every level.
#check SlTwo.SU2.modular
#check SlTwo.SU2.normalizedS_eq
#check SlTwo.SU2.twist_line

-- Lemma 3.3.21 · p. 68. The character sum on P/κQ∨ equals its cardinality if
-- α∈κQ∨ and zero otherwise. Write the simple-coroot lattice as the integral
-- span of a basis and P as its dual. The exponential equals one on every
-- weight precisely when α/κ lies in the double dual, hence in Q∨.
#check levelPairing_annihilator
#check levelPairingCharacter_sum
#check AddChar.sum_eq_ite

-- Example 3.3.22 · pp. 68–69. For sl₂, sₐᵦ=√(2/κ)sin(π(a+1)(b+1)/κ),
-- 0≤a,b≤κ−2. Symmetry is immediate from the product in the argument. At rational
-- nonintegral κ the analogous matrix may be singular. For integral κ the Kac–Peterson
-- character matrices agree after dividing the diagonal twist by ζ.
#check slTwoS
#check slTwoS_symm
-- The recoupling construction gives these modular categories for every k≥0.
-- At positive level the comparison with the tensor-generated tilting
-- quotient preserves spin ½ and the transported ribbon structure.
#check QuantumSL2.Weyl.principal_tensor_equivalent
#check QuantumSL2.Weyl.Principal.ribbon_equivalent
#check SlTwo.SU2.modular
#check SlTwo.SU2.normalizedS_eq
#check SlTwo.SU2.twist_line
#check SlTwo.SU2.multiplicity
#check SlTwo.verlinde
-- At level 2 (κ=4), reordering the Ising labels and dividing the EGNO matrix by 2
-- gives exactly the three-by-three sine table. This identifies the S entries.
#check slTwoS_level_two_eq_ising
#check Ising.sMatrix_eq

-- Proposition 3.3.23 · p. 69. Statement only. At level k=κ−h∨ the complexified
-- Verlinde algebra is the classical complexified representation ring modulo the
-- linear span of [Vλ]−det(w)[V_{w·λ}] for w∈Wᵃ with both weights dominant.
-- Every Weyl column has the affine sign law. Given an evaluation
-- homomorphism realizing these columns, an alcove basis and the orbit
-- dichotomy, the linear span is already its kernel, hence an ideal.
#check VerlindePresentation.column_affine
#check VerlindePresentation.presentation
#check VerlindePresentation.quotient
#check VerlindePresentation.rankOne_reduce
-- The all-type reduction is unconditional for the vector space of
-- dominant labels. The algebra presentation requires the classical
-- character homomorphism and its values on a spanning family.
#check WZW.DynkinType.affine_reduce
#check WZW.DynkinType.foldWeightsEquiv
#check WZW.DynkinType.characterBasis
#check WZW.DynkinType.character_quotient
#check WZW.DynkinType.kacWalton
-- In rank one the fusion characters multiply according to the truncated rule.
#check SlTwo.character_law
#check SlTwo.verlinde

end Chapter03
end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
