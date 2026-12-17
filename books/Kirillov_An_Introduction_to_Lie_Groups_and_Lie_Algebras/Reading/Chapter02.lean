/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:44:24 +08:00
-/
module

public import CatLib.LieTheory.AdjointFixedVectors
public import CatLib.LieTheory.ClosedImage
public import CatLib.LieTheory.SpecialLinearMatrices
public import CatLib.LieTheory.SurjectiveDifferential
public import CatLib.LieTheory.SpecialUnitaryTwo
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Covering.Quotient
public import CatLib.LieTheory.LieGroups
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Covering.FundamentalGroupCircle

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory

open scoped Manifold ContDiff

/-! ## Chapter 2. Lie Groups: Basic Definitions -/
section Chapter02

/-! ### 2.1. Reminders from differential geometry (p. 13) -/

-- The fiber at m of the tangent bundle TM is TₘM. A vector field assigns a tangent
-- vector to each point. The differential f∗ at x is written mfderiv I J f x.
#check TangentSpace
#check TangentBundle
#check mfderiv

-- In local coordinates an immersion is inclusion into a complemented coordinate
-- subspace. An embedding also induces the subspace topology on its image.
#check Manifold.IsImmersion
#check Topology.IsEmbedding

/-! ### 2.2. Lie groups, subgroups, and cosets -/

-- Definition 2.1 (p. 14). Smooth multiplication and inversion on a real manifold;
-- morphisms are smooth group homomorphisms. Kirillov takes finite-dimensional
-- Hausdorff manifolds, with at most countably many connected components.
#check LieGroup
#check ContMDiffMonoidMorphism

-- Remark 2.2 (p. 14). Statement only. A locally Euclidean Hausdorff topological
-- group has a compatible real analytic Lie group structure, unique up to the
-- analytic isomorphism inducing the identity on the underlying group.

-- Definition 2.3 (p. 14). Complex Lie groups have holomorphic group operations;
-- ω denotes analytic regularity, and the model I is over ℂ.
section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    (I : ModelWithCorners ℂ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
#check LieGroup I ω G
end

-- Remark 2.4 (p. 14). The base field also specifies the scalar field of tangent
-- spaces and the differentiability required of maps and submanifolds.

-- Example 2.5 (pp. 14–15). Real vector spaces are additive Lie groups. Other
-- examples include ℝˣ, the positive reals, the circle, GLₙ and the classical groups.
#synth LieAddGroup 𝓘(ℝ) ∞ ℝ
#synth LieGroup 𝓘(ℝ) ∞ ℝˣ
#synth LieGroup (𝓡 1) ω Circle
-- Statement only for the diffeomorphism SU(2) ≃ S³. Its coordinates are the first
-- row (α, β) with |α|² + |β|² = 1; the second row is (−conj β, conj α).
#check Matrix.mem_specialUnitaryGroup_iff
#check suTwo_mem_iff

-- Theorem 2.6 (p. 15). The identity component is normal. It is open in a locally
-- connected group, so its quotient is discrete. The open component inherits the
-- Lie structure by restriction of charts, using the open-subgroup theorem below.
section
variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] [IsTopologicalGroup G] [LocallyConnectedSpace G]
#check openSubgroup_lieGroup I (Subgroup.connectedComponentOfOne G)
  (show IsOpen (connectedComponent (1 : G)) from isOpen_connectedComponent)
end
#check identityComponent_normal
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyConnectedSpace G] : DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
  QuotientGroup.discreteTopology (show IsOpen (connectedComponent (1 : G)) from
    isOpen_connectedComponent)

-- Theorem 2.7 (p. 15). Statement only. Fix a lift of 1 to the universal cover of a
-- connected Lie group G. The cover has a unique Lie group structure with this identity
-- and homomorphic projection; its kernel is discrete, central, and isomorphic to π₁(G).
-- A checked instance of the fundamental group computation for ℝ → ℝ/pℤ (p > 0).
#check AddCircle.windingNumberIso
#check discrete_normal_le_center
-- Given a covering homomorphism with simply connected total space, its
-- kernel is discrete, central and isomorphic to the full fundamental group.
-- Constructing the Lie group structure on the cover remains.
#check covering_kernel

-- Definition 2.8 (p. 15). A closed Lie subgroup is a subgroup whose inclusion
-- is an embedded submanifold over the same base field as G.

-- Theorem 2.9 (pp. 15–16). An embedded Lie subgroup is locally closed and hence
-- closed. The checked implication uses the underlying topological group.
#check Subgroup.isClosed_of_isLocallyClosed
-- Statement only for the converse. Every closed subgroup of a real Lie group
-- admits an embedded real Lie subgroup structure.
-- The open-subgroup case follows by restricting the ambient atlas.
#check openSubgroup_lieGroup

-- Corollary 2.10 (p. 16). Any identity neighborhood generates a connected G.
#check closure_eq_top_of_identity_nhds
-- Part (2). A Lie homomorphism into a connected group with
-- surjective differential at the identity is surjective.
#check range_mem_nhds_of_surjective_mfderiv
#check surjective_of_surjective_mfderiv_one

-- Theorem 2.11 (p. 16). Statement only. For an embedded H of dimension k in an
-- n-dimensional Lie group G, G/H is an (n−k)-manifold. Its projection is a locally
-- trivial smooth bundle with fiber H and TₑH(G/H) ≃ TₑG/TₑH, where eH is the
-- identity coset. For normal H, the quotient is a Lie group over the same field.
#check QuotientGroup.mk
#check QuotientGroup.isOpenMap_coe
#check Subgroup.isQuotientCoveringMap

-- Corollary 2.12 (pp. 16–17). Statement only. For connected H the projection
-- induces π₀(G) ≃ π₀(G/H). For G and H connected the bundle gives the exact segment
-- π₂(G/H) → π₁(H) → π₁(G) → π₁(G/H) → 1.
#check Topology.IsCoinducing.preimage_connectedComponent
#check Topology.IsCoinducing.image_connectedComponent

/-! ### 2.3. Analytic subgroups and homomorphism theorem -/

-- Example 2.13 (p. 17). The line of irrational slope winds densely through the
-- two-torus. Above a fixed first coordinate, integer changes of the lift give a dense circle orbit.
#check denseRange_irrational_winding

-- Definition 2.14 (pp. 17–18). An immersed Lie subgroup H carries its own manifold
-- topology, with an immersive inclusion. This permits the irrational winding. An
-- immersed subgroup whose image is closed is embedded. Apply the open
-- mapping theorem to the inclusion with codomain restricted to its closed
-- image. The domain is σ-compact and the image is locally compact.
#check Manifold.IsImmersion
#check MonoidHom.isOpenMap_of_sigmaCompact
#check closed_immersion_isSmoothEmbedding

-- Theorem 2.15 (p. 18). Every Lie homomorphism f identifies its abstract quotient
-- G₁/ker f with its image. Statement only for the smooth conclusions. The kernel
-- is a closed normal Lie subgroup and the induced injection is an immersion.
-- If the image is embedded, it is closed and this identification is a Lie group isomorphism.
#check QuotientGroup.quotientKerEquivRange
-- For a closed image, the isomorphism is also a homeomorphism.
#check closedRangeEquiv

/-! ### 2.4. Action of Lie groups on manifolds and representations -/

-- Definition 2.16 (p. 18). A left action is smooth jointly in (g,m).
-- For holomorphic actions choose complex models and analytic regularity.
#check ContMDiffSMul

-- Example 2.17 (p. 18). GLₙ(ℝ) acts on column vectors. Orthogonal and unitary
-- matrices preserve the norm and act on the real and complex unit spheres.
-- Matrix-vector multiplication gives the underlying linear operation.
#check Matrix.mulVec_mulVec

-- Definition 2.18 (p. 18). A representation sends group elements to linear
-- endomorphisms, with ρ(gh) = ρ(g)ρ(h). In finite dimension the book additionally
-- requires smoothness/holomorphicity. Intertwiners commute with each ρ(g).
#check Representation
#check Representation.IntertwiningMap

-- Remark 2.19 (p. 18). A real Lie group may act by complex-linear operators.
-- Equations (2.1)–(2.2) (p. 19). On functions, g acts by f(m) ↦ f(g⁻¹m);
-- on fields it acts by v ↦ (m ↦ d(g·) at g⁻¹m applied to v(g⁻¹m)).
-- At a common fixed point, the differentials act on its tangent space.

/-! ### 2.5. Orbits and homogeneous spaces -/

-- Equation (2.3) (p. 19). The orbit consists of g • m, the stabilizer of g fixing m.
#check MulAction.orbit
#check MulAction.stabilizer

-- Theorem 2.20 (p. 19). The stabilizer is closed and its left cosets parametrize
-- the orbit. Statement only for its embedded Lie structure and the induced injective immersion.
#check isClosed_point_stabilizer
#check MulAction.orbitEquivQuotientStabilizer

-- Corollary 2.21 (p. 19). Statement only. The orbit is immersed with tangent at m
-- isomorphic to Lie(G)/Lie(Gₘ) as vector spaces. If the orbit is embedded, the
-- orbit identification G/Gₘ → Gm is a diffeomorphism.
#check LinearMap.quotKerEquivRange

-- Definition 2.22 (p. 19). A homogeneous G-manifold has a transitive smooth
-- G-action. IsPretransitive expresses transitivity of its underlying action.
#check MulAction.IsPretransitive

-- Corollary 2.23 (p. 19). Statement only. For a homogeneous G-space M the orbit
-- map G → M at m is a locally trivial bundle with fiber Gₘ.
#check MulAction.orbitEquivQuotientStabilizer
-- The orbit map is open and the coset bijection is a homeomorphism.
-- Local smooth sections are the remaining bundle input.
#check isOpenMap_smul_of_sigmaCompact
#check homogeneous_cosets

-- Example 2.24 (pp. 19–20). Statement only. For n ≥ 2 the real and complex sphere
-- actions give bundles SO(n−1) → SO(n) → Sⁿ⁻¹ and SU(n−1) → SU(n) → S²ⁿ⁻¹.
-- More generally a transitive action on a set identifies it with G/H and hence
-- equips it with a manifold structure when its stabilizer H is a closed Lie subgroup.
#check Matrix.mem_specialOrthogonalGroup_fin_two_iff

-- Example 2.25 (p. 20). Statement only. The complete real flags V₀ < ⋯ < Vₙ,
-- dim Vᵢ = i, form GLₙ(ℝ)/B for the upper triangular subgroup B. Their manifold
-- dimension is n(n−1)/2. A flag in the lattice of subspaces is a maximal chain.
#check Flag

-- The orbit quotient need not be Hausdorff. A proper action on a Hausdorff
-- space does have Hausdorff quotient (under the separation hypotheses below).
#check t2Space_quotient_mulAction_of_properSMul

/-! ### 2.6. Left, right, and adjoint action -/

-- Left translation is h ↦ gh, the book's right action is h ↦ hg⁻¹, and composing
-- them gives conjugation. Its differential at 1 is Ad(g) on the tangent space.
#check MulAut.conj

-- Definition 2.26 (p. 21). A left-invariant field is fixed under pullback by every
-- left translation. Right invariance uses right translations; bi-invariance requires both.
#check mpullback_mulInvariantVectorField

-- Theorem 2.27 (p. 21). Evaluation at 1 identifies invariant fields with T₁G.
-- The local theorem proves uniqueness of the left-invariant extension, and the
-- formula below recovers its initial value. For right translations the same
-- evaluation and extension are inverse by the two right-invariance identities.
#check rightInvariantField_mul
#check rightInvariantField_one
#check rightInvariantField_eq_extension
#check leftInvariantField_eq_extension
section
variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsManifold I 1 G]
example (v : GroupLieAlgebra I G) : mulInvariantVectorField v 1 = v := by
  have h : (fun x : G ↦ 1 * x) = id := funext one_mul
  unfold mulInvariantVectorField
  erw [h, mfderiv_id]
  rfl
end

-- Theorem 2.28 (p. 21). Evaluation at 1 is a linear isomorphism from bi-invariant
-- fields to the vectors fixed by every adjoint operator. The inverse extends by left translation.
#check translations_eq_iff_adjoint_fixed
#check biInvariantFieldEquivAdjointFixed

/-! ### 2.7. Classical groups -/

-- The list on pp. 21–22 includes real/complex GL, SL, O, SO, the indefinite
-- orthogonal groups, Sp(n,K) on K²ⁿ, U(n), SU(n), and compact Sp(n).
#check Matrix.symplecticGroup
-- Equations (2.6)–(2.7) (p. 22). Matrix exp sums Xᵏ/k!. Near 1 the logarithm
-- of 1+X sums (−1)ᵏ⁺¹Xᵏ/k for k ≥ 1.
#check NormedSpace.exp_eq_tsum
#check NormedSpace.log_eq_tsum

-- Theorem 2.29 (pp. 22–23). The exponential has value 1 and derivative id at 0.
-- Commuting matrices exponentiate sums to products. Exponentials are invertible;
-- t ↦ exp(tX) is a one-parameter subgroup and exp commutes with conjugation and transpose.
#check NormedSpace.exp_zero
#check hasFDerivAt_exp_zero
#check Matrix.exp_add_of_commute
#check Matrix.isUnit_exp
#check matrix_exp_add_time
#check Matrix.exp_units_conj
#check Matrix.exp_transpose
-- Statement only for the local logarithm identities. Near 0 and 1, exp and log
-- are inverse; for commuting X,Y sufficiently near 1, log(XY) = log X + log Y.
-- The neighborhood matters even for a complex scalar.
#check hasStrictFDerivAt_exp_zero
#check HasStrictFDerivAt.toOpenPartialHomeomorph
#check Complex.log_exp
#check Complex.exp_log

-- Theorem 2.30 (pp. 23–24). Statement only. Near 1, matrix log takes each listed
-- classical group bijectively to a neighborhood of 0 in its matrix Lie algebra,
-- with inverse exp. For SL impose tr X = 0, for O and SO impose Xᵀ + X = 0,
-- for U impose X* + X = 0 and for SU also tr X = 0. The symplectic condition
-- is XᵀJ + JX = 0; compact Sp also imposes the skew-Hermitian condition.
#check LieAlgebra.SpecialLinear.sl
#check LieAlgebra.Orthogonal.mem_so
#check NormedSpace.exp_mem_unitary_of_mem_skewAdjoint

-- Corollary 2.31 (p. 23). Statement only. These local charts make the classical
-- groups Lie groups with precisely those tangent spaces at 1, of the same dimension
-- over the defining field. U(n), SU(n) and compact Sp(n) use real dimensions.
#check Module.finrank_matrix
#check finrank_specialLinear

-- Tables 1–3 (p. 25). Statement only. For n ≥ 3, O(n) has two components and
-- SO(n), U(n), SU(n), Sp(n) are connected. Their dimensions are n(n−1)/2,
-- n(n−1)/2, n², n²−1 and n(2n+1); the respective π₁ groups are ℤ/2, ℤ/2, ℤ, 0, 0.
-- For GLₙ(ℝ), SLₙ(ℝ), Sp(n,ℝ) the dimensions are n², n²−1, n(2n+1);
-- π₀ has size 2,1,1 and π₁ is ℤ/2, ℤ/2, ℤ (n ≥ 3). Over ℂ, GL and SL are
-- connected, with π₁ = ℤ and 0. O has two components and SO is connected. Their
-- π₁ is ℤ/2 for n ≥ 3; in rank n=2 it is ℤ. For n ≥ 3, Spin(n) → SO(n)
-- is the universal twofold cover. Mathlib constructs Spin from the Clifford algebra.
-- The trace functional has rank one, giving dimension n²−1 in the SL column.
#check finrank_specialLinear
#check spinGroup

end Chapter02

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
