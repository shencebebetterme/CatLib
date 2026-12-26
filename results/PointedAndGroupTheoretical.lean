/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:17:04 +08:00
-/
module

public import CatLib.FusionCategory.Pointed
public import CatLib.FusionCategory.Pointed.Isometry
public import CatLib.Models.GradedVec.TwistedDouble

/-! # Pointed and group-theoretical fusion categories -/

-- Vec_G^ω has finite-dimensional graded spaces as objects and associator ω(a,b,c).
-- It is a pointed fusion category when G is finite.
#check CatLib.TwistedGradedVec
#check CatLib.TwistedGradedVec.pointedFusionStructure

-- Abelian H³, regrading and the intrinsic self-crossing form (R605–608).
-- The marked statements specify the image of every line or simple.
#check CatLib.AbelianThreeCocycle.traceEquivUnits
#check CatLib.AbelianThreeCocycle.class_eq_pullClass_iff
#check CatLib.AbelianThreeCocycle.exists_functor_iff_pullClass
#check CatLib.AbelianThreeCocycle.exists_equivalence_on_lines_iff
#check CatLib.AbelianThreeCocycle.braided_equivalent_iff_pullClass
#check CatLib.PointedBraiding.exists_equivalence_on_units_iff
#check CatLib.PointedBraiding.braided_equivalent_iff_isometry
#check CatLib.PointedBraiding.graded_equivalence_delta
#check CatLib.TensorCategory.VecG.pushforward_on_degrees
#check CatLib.TensorCategory.VecG.functor_on_delta_iff
#check CatLib.PointedBraiding.lift_on_lines
#check CatLib.PointedBraiding.lift_on_simples
#check CatLib.PointedBraiding.exists_functor_on_units_iff
#check CatLib.PointedBraiding.transparent_rep_iff
#check CatLib.PointedBraiding.muger_iff_perfect

-- The class [ω] belongs to H³(G,kˣ). Equality [ω] = [η] yields a k-linear
-- tensor equivalence whose tensorator on grades a,b is multiplication by j(a,b).
#check CatLib.IsAssociatorCocycle.cohomologyClass_eq_iff
#check CatLib.TwistedGradedVec.ofClass
#check CatLib.TwistedGradedVec.equivalent_ofClass
#check CatLib.TwistedGradedVec.gaugeTensor
#check CatLib.TwistedGradedVec.equivalent_of_cohomologyClass_eq

-- With degrees fixed, Vec_G^ω and Vec_G^η are linearly tensor equivalent exactly when [ω] = [η].
#check CatLib.TwistedGradedVec.equivalent_preserving_lines_iff

-- The tensor-invertible classes of Vec_G^ω form the group G, via g ↦ [k_g].
-- A tensor equivalence of two models therefore recovers an isomorphism of grading groups.
#check CatLib.TwistedGradedVec.gradingGroupEquiv
#check CatLib.TwistedGradedVec.gradingGroupOfEquivalence

-- Allowing arbitrary relabelings, equivalence is equivalent to the existence of
-- f : G ≃* H with [ω] = [f*η]. Pullback along f gives the relabeling functor.
#check CatLib.TwistedGradedVec.regrade
#check CatLib.TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass

-- In a pointed fusion category the multiplicity spaces Hom(S_g,X) give a graded
-- presentation with a natural comparison F(X) ⊗ F(Y) ≅ F(X ⊗ Y).
#check CatLib.PointedFusionCategory.exists_gradedPresentation

-- Every pointed fusion category over algebraically closed k has a k-linear tensor
-- equivalence Vec_G^ω ≌ C for some finite G. Together with uniqueness above,
-- this classifies the categories by (G,[ω]) up to group isomorphism.
#check CatLib.PointedFusionCategory.exists_twistedGradedEquivalence

-- On a semisimple module category the action g • [i] = [k_g · i] is transitive
-- exactly when the module category is indecomposable.
#check CatLib.TwistedGradedVec.indecomposable_iff_pretransitive

-- The graded component [i,j]_g is Hom(k_g · i,j). At any simple i, the internal
-- End algebra is supported on Stab(i) and its right modules recover the category.
#check CatLib.TwistedGradedVec.internalHomComponent
#check CatLib.TwistedGradedVec.internalEndIsoStabilizer

-- The stabilizer H admits a multiplication cochain dψ = (ω|H)⁻¹. The algebra
-- k_ψ[H] has e_a e_b = ψ(a,b)e_ab, and its right modules recover the original action.
#check CatLib.GradedVec.SubgroupAlgebra.algebra
#check CatLib.exists_subgroupAlgebraCochain_iff
#check CatLib.TwistedGradedVec.exists_twistedSubgroupModuleEquivalence

-- gH labels the class of k_g · i. Changing the basepoint conjugates H.
-- With H fixed, changing e_a to s(a)e_a gives exactly the algebra isomorphisms up to existence.
#check CatLib.TwistedGradedVec.cosetSimpleEquiv
#check CatLib.TwistedGradedVec.exists_conjugate_stabilizers
#check CatLib.GradedVec.SubgroupAlgebra.iso_iff_rescaling

-- Each admissible (H,ψ) gives an indecomposable semisimple module category.
-- Its regular module has stabilizer H and its simples are the free lines indexed by G/H.
#check CatLib.GradedVec.SubgroupAlgebra.semisimple_indecomposable
#check CatLib.GradedVec.SubgroupAlgebra.stabilizer_regular

-- C(G,ω,H,ψ) consists of k_ψ[H]-bimodules with tensor product over k_ψ[H].
-- Over algebraically closed k of characteristic zero these are fusion categories.
-- They exhaust the group-theoretical fusion categories up to k-linear tensor equivalence.
#check CatLib.GroupTheoreticalCategory
#check CatLib.GroupTheoreticalCategory.fusion
#check CatLib.GroupTheoreticalCategory.isGroupTheoretical
#check CatLib.GroupTheoreticalCategory.centerEquivalence
#check CatLib.IsGroupTheoreticalFusion.exists_bimodulePresentation

-- The associative DPR algebra has basis E(g,x), indexed by G × G. Its product
-- is twisted composition of conjugation arrows, so dim D^ω(G) = |G|².
#check CatLib.TwistedDouble.Algebra
#check CatLib.TwistedDouble.basis_mul
#check CatLib.TwistedDouble.finrank

-- On C_G(g) the multiplier θ_g satisfies the ordinary projective cocycle identity.
#check CatLib.doubleTheta_centralizer

-- ΔE(g,x) sums over the factorizations ab = g with coefficient γ_x(a,b).
-- The counit ε(E(g,x)) = δ_{g,1} recovers the input on either side of Δ.
#check CatLib.TwistedDouble.coproduct_basis
#check CatLib.TwistedDouble.counit_basis
#check CatLib.TwistedDouble.counit_left
#check CatLib.TwistedDouble.counit_right

-- On three fluxes Φ acts by ω(a,b,c)⁻¹. It conjugates (Δ ⊗ id)Δ to (id ⊗ Δ)Δ
-- and satisfies the pentagon in the fourth tensor power of the double.
#check CatLib.TwistedDouble.quasiBialgebra
#check CatLib.TwistedDouble.associator_val
#check CatLib.TwistedDouble.quasi_coassoc

-- The bijective antipode sends E(g,x) to a scalar multiple of E(x⁻¹g⁻¹x,x⁻¹).
-- Together with α = 1 and β = ∑_a ω(a,a⁻¹,a)p_a it satisfies both quasi-Hopf triangles.
#check CatLib.TwistedDouble.antipode_basis
#check CatLib.TwistedDouble.quasiAntipode
#check CatLib.TwistedDouble.isQuasiHopf

-- R = ∑_g p_g ⊗ U_g is invertible and conjugates Δ to the opposite coproduct.
#check CatLib.TwistedDouble.rMatrix_val
#check CatLib.TwistedDouble.rMatrix_intertwines

-- Every finite-dimensional right D^ω(G)-module has flux spaces V_g = Vp_g.
-- Its half-braiding in Vec_G^ω sends v_g ⊗ w_x to w_x ⊗ v_g E(g,x).
#check CatLib.TwistedDouble.fluxTransport
#check CatLib.TwistedDouble.representationCenter

/-! For a fixed graded space V, evaluation on lines identifies half-braidings
with θ-projective conjugation actions. For finite G, the action on ∏_a V_a
sends E(a,x) to the transport from a to x⁻¹ax. -/
#check CatLib.TwistedGradedVec.halfBraidingEquivAction
#check CatLib.GradedVec.ConjugationAction.totalRepresentation_basis
#check CatLib.TwistedDouble.centerFunctor
#check CatLib.TwistedDouble.recoveryIso

/-! The linear braided equivalence Z(Vec_G^ω) ≌ Repᵣ(D^ω(G)) on finite right
modules. On fluxes (a,b) the coproduct contributes γ_x(a,b), and the braiding
sends v_a ⊗ w_b to w_b ⊗ v_a U_b. -/
#check CatLib.TwistedDouble.Rep
#check CatLib.TwistedDouble.tensorFlux
#check CatLib.TwistedDouble.tensorVector_basis
#check CatLib.TwistedDouble.associator_tensorVector
#check CatLib.TwistedDouble.braiding_tensorVector
#check CatLib.TwistedDouble.braidedCenterEquivalence
#check CatLib.TwistedDouble.exists_braidedCenterEquivalence

/-! ## Simple modules of the twisted double

The fibre at g carries the factor set θ_g on C_G(g). Projective induction
gives a bijection ⨿_[g] Irr_{θ_g}(C_G(g)) ≃ O(Repᵣ(D^ω(G))) over any field. -/
#check CatLib.ProjectiveRightAction
#check CatLib.ProjectiveIrrepClass
#check CatLib.TwistedDouble.simple_iff_orbit_irreducible
#check CatLib.ConjugacySection.inducedModule
#check CatLib.ConjugacySection.restrictionIso
#check CatLib.ConjugacySection.finrank_induced
#check CatLib.TwistedDouble.simpleClassification

/-! ## Dimensions and the spherical center

Over an algebraically closed field of characteristic zero, FPdim Repᵣ(D^ω(G)) = |G|².
Over ℂ the normalization d(k_g) = 1 gives d([g],π) = |[g]| dim π. -/
#check CatLib.TwistedDouble.repFusion
#check CatLib.TwistedDouble.globalFPDim
#check CatLib.TwistedDouble.fpDim_simpleModule
#check CatLib.TwistedGradedVec.centerRibbon_modular
#check CatLib.TwistedDouble.quantumDim_simpleModule

/-! ## Characters, S-matrix and fusion

Only commuting degrees contribute to Sᵢⱼ = |G|⁻¹ ∑_{ab=ba} χᵢ(a,b) χⱼ(b,a).
Verlinde's sum computes dim Hom(Mₗ, Mᵢ ⊗ Mⱼ) for the induced right modules. -/
#check CatLib.TwistedGradedVec.centerTrace_eq_totalTrace
#check CatLib.ConjugacySection.inducedCharacter
#check CatLib.TwistedDouble.centerClassification
#check CatLib.TwistedDouble.labelS
#check CatLib.TwistedDouble.normalizedS_label
#check CatLib.FusionCenter.center_verlinde
#check CatLib.TwistedDouble.fusionMultiplicity_label

/-! The categorical twist restricts to r_g on the g-flux.
Thus T is diagonal with entry tr π(g) / dim π at ([g],π). -/
#check CatLib.FusionCenter.twist_on_simple_component
#check CatLib.TwistedGradedVec.twist_on_flux
#check CatLib.TwistedDouble.labelT
#check CatLib.TwistedDouble.twistScalar_label

/-! ## Fusion subcategories of the twisted double

The parameters are commuting normal subgroups K,H and an invariant
ω-bicharacter B. In S(K,H,B), each nonzero M p_a has a ∈ K and H acts
through B(a,−). The centralizer is S(H,K,(Bᵀ)⁻¹). -/
#check CatLib.DoubleTriple
#check CatLib.TwistedGradedVec.centralizes_iff_flux
#check CatLib.DoubleTriple.centralizer_subcategory
#check CatLib.TwistedDouble.subcategoryClassification
#check CatLib.TwistedDouble.subcategoryClassification_iff

/-! ## Lagrangian algebras

For nonzero indecomposable semisimple C_A, the full center Z(A) is
Lagrangian in Z(C). In the twisted double all such algebras arise from
Z(k_ψ[H]), with dψ = (ω|H)⁻¹, up to algebra isomorphism. -/
#check CatLib.FullCenter.lagrangian
#check CatLib.IsLagrangianAlgebra.isIso
#check CatLib.TwistedGradedVec.exists_subgroupFullCenter
#check CatLib.TwistedDouble.subgroupLagrangian
#check CatLib.TwistedDouble.subgroupLagrangian_iso_of_morita
#check CatLib.TwistedDouble.lagrangian_iff_subgroup

/-! ## Equivariant twisted subgroup algebras

For F ◁ H ≤ G, transfer gives one line for each (a,xH) with x⁻¹ax ∈ F.
Its dimension is [G:H]|F|. On F the action is determined by γ. -/
#check CatLib.TwistedEtaleDatum
#check CatLib.TwistedEtaleDatum.gamma_coboundary
#check CatLib.TwistedEtaleDatum.epsilon_action
#check CatLib.TwistedEtaleDatum.epsilon_product
#check CatLib.TwistedEtaleDatum.epsilon_comm
#check CatLib.TwistedEtaleDatum.epsilon_on_F
#check CatLib.IsSubgroupAlgebraCochain.fullSupport
#check CatLib.TwistedEtaleDatum.algebra
#check CatLib.TwistedEtaleDatum.connectedEtale
#check CatLib.TwistedEtaleDatum.fpDim
#check CatLib.TwistedEtaleDatum.local_globalFPDim
#check CatLib.TwistedEtaleDatum.lagrangian_iff

/-! Every connected étale L is isomorphic to one of the section algebras.
The Lagrangian case has full support and needs only (H,γ). -/
#check CatLib.TwistedGradedVec.exists_etaleDatum
#check CatLib.TwistedGradedVec.connectedEtale_iff_datum
#check CatLib.TwistedGradedVec.connectedEtale_iff_unitaryDatum
#check CatLib.TwistedGradedVec.lagrangian_iff_fullSupport

/-! Evaluation at 1 identifies A(H,H,γ,ε_γ) with Z(k_γ[H]).
Morita equivalent subgroup algebras therefore yield isomorphic section algebras. -/
#check CatLib.TwistedEtaleDatum.fullSupportIsoFullCenter
#check CatLib.TwistedEtaleDatum.fullSupport_iso_of_morita

/-! ## The quotient group after condensation

The extension A(H,F) → A(F,F) gives a Lagrangian L of dimension |H/F|
in the local category. The H/F-action gives |H/F| independent endomorphisms.
For any Lagrangian L in nondegenerate D, dim End(L) = rank(D_L). -/
#check CatLib.TwistedEtaleDatum.inclusion
#check CatLib.TwistedEtaleDatum.localCover_lagrangian
#check CatLib.TwistedEtaleDatum.localCover_action
#check CatLib.CentralCondensation.lagrangian_end_finrank
#check CatLib.pointed_iff_globalFPDim_eq_rank
#check CatLib.PointedFusionCategory.exists_normalizedPresentation

/-! An independent action of order FPdim(L) recovers the grading group.
For any connected étale A in Z(Vec_G^ω), the local category is braided
equivalent to Z(Vec_{H/F}^η) for a normalized U(1)-valued cocycle η. -/
#check CatLib.HasIndependentAction.exists_centerEquivalence
#check CatLib.TwistedEtaleDatum.exists_local_center_equivalence
#check CatLib.TwistedGradedVec.connectedEtale_condensation
#check CatLib.TwistedGradedVec.lagrangian_iff_circle_fullSupport

/-! ## Twin Algebras, Section II

Lemma II.5 and Corollary II.6. Conjugate H and F by the same x and
compare γ and ε in a common basis. For F = H the γ equation suffices. -/
#check CatLib.TwistedEtaleDatum.iso_iff_conjugate_left
#check CatLib.TwistedEtaleDatum.iso_iff_unitary_conjugate_left
#check CatLib.TwistedEtaleDatum.lagrangian_iso_iff_conjugate_left

/-! Proposition II.7. The multiplicity of S_z is dim Hom(S_z,A).
The character sum uses fixed cosets yH with y⁻¹by ∈ H and y⁻¹ay ∈ F. -/
#check CatLib.TwistedDouble.labelCharacter_orthogonality
#check CatLib.TwistedEtaleDatum.simpleMultiplicity
#check CatLib.TwistedEtaleDatum.simpleMultiplicityLeft
#check CatLib.TwistedEtaleDatum.anyonDecomposition

/-! Proposition II.11. On algebra classes [A] ≤ [B] iff A embeds in B.
After choosing frames, the stabilizer shrinks and the support grows. -/
#check CatLib.CondensableAlgebraClass.of_le_of_iff_embedding
#check CatLib.CondensableAlgebraClass.strictMono_fpDim
#check CatLib.TwistedEtaleDatum.BlockEmbedding
#check CatLib.TwistedEtaleDatum.le_iff_blockEmbedding
#check CatLib.TwistedEtaleDatum.lt_of_restriction_left

/-! Corollary II.12. For F ⋖ H the Lagrangian extensions are L(F,γ)
and possibly L(H,ψ). A single class forces [η] ≠ 0 in H³(H/F,U(1)). -/
#check CatLib.IsSubLagrangianAlgebra
#check CatLib.lagrangianExtensions
#check CatLib.TwistedEtaleDatum.subLagrangian_iff_covBy
#check CatLib.TwistedEtaleDatum.IsSubLagrangian.count
#check CatLib.TwistedGradedVec.subLagrangian_one_or_two
#check CatLib.TwistedGradedVec.subLagrangian_anomaly
