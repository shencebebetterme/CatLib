/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:48:23 +08:00
-/
module

public import CatLib.LieTheory.SpecialLinearMatrices
public import CatLib.LieTheory.SpecialUnitaryRealForm
public import CatLib.LieTheory.OneParameter
public import CatLib.LieTheory.RightBracket
public import CatLib.LieTheory.ClosedImage
public import CatLib.LieTheory.CoordinateRotations
public import CatLib.LieTheory.OpenSubgroup
public import CatLib.LieTheory.SpecialUnitaryTwo
public import CatLib.LieTheory.SkewAdjointRealForm
public import CatLib.RepresentationTheory.TangentBilinear
public import Mathlib.Topology.Covering.Quotient
public import CatLib.LieTheory.LieGroups
public import CatLib.LieTheory.ScalarExtension
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory

open scoped Manifold ContDiff

/-! ## Chapter 3. Lie Groups and Lie algebras -/
section Chapter03

/-! ### 3.1. Exponential map -/

-- Proposition 3.1 (pp. 29–30). Statement only. For any x ∈ T₁G there is a unique
-- smooth homomorphism γₓ : (K,+) → G with γₓ′(0) = x; for complex groups it is
-- holomorphic. The local ODE existence theorem on a real manifold is one ingredient.
section OneParameter
variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
#check (∀ v : GroupLieAlgebra 𝓘(𝕜, E) G, ∃! γ : 𝕜 → G, IsOneParameterSubgroupWithVelocity γ v)
end OneParameter
#check exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
#check oneParameter_eq_exp

-- Definition 3.2 (p. 30). Define exp(x) = γₓ(1). Uniqueness gives γₓ(t) = exp(tx).
-- The tangent vector prescribing γₓ belongs to the following type.
#check GroupLieAlgebra

-- Example 3.3 (p. 30). The matrix exponential has the one-parameter group law;
-- differentiating t ↦ exp(tX) gives its initial velocity X. This identifies it
-- with the group exponential in a matrix Lie group by Proposition 3.1.
#check matrix_exp_add_time
#check hasDerivAt_exp_smul_const

-- Example 3.4 (p. 30). For the additive real line γₐ(t) = ta, so exp(a) = a.
example (a : ℝ) : HasDerivAt (fun t : ℝ ↦ t * a) a 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const a

-- Example 3.5 (p. 30). On ℝ/ℤ the exponential is reduction modulo ℤ. In
-- multiplicative circle coordinates this becomes a ↦ exp(2πia).
example (a : ℝ) : AddCircle.toCircle (a : AddCircle (1 : ℝ)) =
    Circle.exp (2 * Real.pi * a) := by simp [AddCircle.toCircle_apply_mk]

-- Proposition 3.6 (p. 30). Statement only. The complete flow of a left-invariant
-- field through g is t ↦ g exp(tx), where x is its value at 1. For a right-invariant
-- field the order reverses, t ↦ exp(tx) g.
#check hasDerivAt_exp_smul_const
#check hasDerivAt_exp_smul_const'

-- Theorem 3.7 (pp. 30–31). Statement only for general Lie groups. exp(0)=1 and
-- d exp₀=id. Locally exp and log are inverse diffeomorphisms, holomorphic over ℂ.
-- Along every line exp((t+s)x)=exp(tx)exp(sx). A Lie morphism F satisfies
-- F(exp x)=exp(dF₁ x); in particular g exp(x)g⁻¹=exp(Ad(g)x).
-- Matrix exponentials provide the following checked cases.
#check Matrix.exp_units_conj
#check hasFDerivAt_exp_zero
#check NormedSpace.map_exp

-- Remark 3.8 (p. 31). The diagonal SL₂(ℝ) matrix with eigenvalues −2 and −1/2
-- has no real logarithm. Any logarithm would commute with it and hence be diagonal.
#check pos_of_exp_eq_diagonal
#check exists_specialLinear_not_exp
-- Statement only for surjectivity on general compact connected Lie groups. The circle case follows.
#check Circle.exp_surjective

-- Proposition 3.9 (p. 31). Statement only. A Lie morphism out of a connected group
-- is determined by its differential at 1. Once exponential coordinates give equality
-- on a neighborhood, the checked theorem extends that equality to the whole group.
#check hom_eq_of_eq_near_one
#check oneParameter_eq_exp

-- Example 3.10 (p. 31). The three skew coordinate-plane generators Jₓ,Jᵧ,J𝓏
-- in so(3,ℝ) exponentiate to rotations by t about their respective axes.
-- Each generator satisfies J³ = −J. The last check gives all three matrices
-- with the signs of §3.10, where the basis brackets are checked.
#check LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ
#check rotation_exp
#check coordinate_rotations

/-! ### 3.2. The commutator -/

-- Lemma 3.11 (p. 32). Statement only. In exponential coordinates the degree-two
-- Taylor expansion of μ(x,y)=log(exp x exp y) is x+y+λ(x,y), with λ alternating
-- bilinear. The book defines [x,y]=2λ(x,y), independent of the higher terms.
-- Mathlib constructs the tangent bracket by taking the bracket of left-invariant fields.
#check GroupLieAlgebra.bracket_def

-- Proposition 3.12 (p. 32). Statement only. The differential of a Lie homomorphism
-- preserves this bracket, as does Ad(g). The logarithm of the group commutator
-- exp x exp y exp(−x) exp(−y) has leading term [x,y] with error of degree ≥3.
-- After bundling a Lie algebra homomorphism this is its bracket-preservation law.
#check LieHom.map_lie

-- Corollary 3.13 (p. 32). An abelian Lie group has zero tangent bracket.
-- Left and right translations agree, so their opposite brackets agree as
-- well. In characteristic zero this forces the bracket to vanish.
#check abelian_tangent

-- Example 3.14 (p. 32). For matrices the bracket is XY−YX. This is its value
-- on the trace-zero matrix Lie algebra, with the inclusion into all matrices explicit.
#check LieAlgebra.SpecialLinear.sl_bracket

/-! ### 3.3. Jacobi identity and the definition of a Lie algebra -/

-- Lemma 3.15 (p. 33). ad(x)y=[x,y]. Statement only for the group comparison:
-- d(Ad)₁ = ad and Ad(exp x) = exp(ad x) on the tangent algebra.
#check LieAlgebra.ad
-- For the algebraic matrix-coefficient tangent, conjugation differentiates to a commutator.
#check CatLib.RepresentationTheory.FunctionTangent.action_linHom

-- Theorem 3.16 (p. 33). The bracket on T₁G satisfies Jacobi, in derivation form.
#check leibniz_lie
-- This instance realizes the bracket on the tangent space as a Lie algebra.
#check instLieAlgebraGroupLieAlgebra

-- Definition 3.17 (pp. 33–34). A Lie algebra has a bilinear alternating bracket
-- satisfying Jacobi. A morphism is linear and preserves brackets. Over ℝ or ℂ,
-- alternation is equivalent to the printed skew-symmetry.
#check LieAlgebra
#check LieHom

-- Example 3.18 (p. 34). Giving a vector space the zero bracket makes it abelian.
-- For any abelian Lie algebra the following example evaluates its bracket.
example {L : Type*} [LieRing L] [IsLieAbelian L] (x y : L) : ⁅x, y⁆ = 0 :=
  trivial_lie_zero L L x y

-- Example 3.19 (p. 34). An associative algebra becomes a Lie algebra by
-- [x,y] = xy−yx, including in the noncommutative case.
#check LieRing.ofAssociativeRing
#check LieAlgebra.ofAssociativeAlgebra

-- Theorem 3.20 (p. 34). The tangent space is canonically a Lie algebra.
-- Statement only for functoriality of the differential and injectivity on Hom
-- when the source group is connected. The precise comparison of the two morphisms is:
#check IntegratesLieHom
#check mfderiv_comp
#check hom_eq_of_eq_near_one

/-! ### 3.4. Subalgebras, ideals, and center -/

-- Definition 3.21 (p. 34). A Lie subalgebra is a subspace closed under internal
-- brackets. An ideal is closed under brackets with the entire algebra, so its
-- quotient carries a Lie bracket making the quotient map a Lie homomorphism.
#check LieSubalgebra
#check LieIdeal
#check LieSubmodule.Quotient.mk_bracket

-- Theorem 3.22 (pp. 34–35). Statement only. The tangent algebra of an immersed
-- subgroup is a Lie subalgebra. For a closed normal H, Lie(H) is an ideal and
-- Lie(G/H) ≃ Lie(G)/Lie(H). Conversely, if H and G are connected and H is closed
-- with Lie(H) an ideal, then H is normal.
#check LieHom.quotKerEquivRange

/-! ### 3.5. Lie algebra of vector fields -/

-- Proposition 3.23 (pp. 35–36). Statement only for the flow comparison. The
-- degree-ts term of Φξᵗ Φηˢ Φξ⁻ᵗ Φη⁻ˢ is generated by a unique vector field
-- [ξ,η]ᴷ. Equivalently it is the derivative at t=0 of (Φξᵗ)∗η. It acts on f as
-- η(ξf)−ξ(ηf). In coordinates its component j is Σᵢ(ηᵢ∂ᵢξⱼ−ξᵢ∂ᵢηⱼ).
-- The fields form a real Lie algebra. Mathlib's usual bracket satisfies Jacobi.
#check VectorField.leibniz_identity_mlieBracket_apply

-- Remark 3.24 (p. 36). Kirillov's sign is the reverse of Mathlib's vector-field
-- bracket: [ξ,η]ᴷ at x is VectorField.mlieBracket I η ξ x. Mathlib's coordinate
-- expression is Dη(x)ξ(x)−Dξ(x)η(x).
#check VectorField.lieBracket_eq

-- Theorem 3.25 (p. 36). Statement only. Differentiating a left G-action gives
-- x ↦ (m ↦ d/dt|₀ exp(tx)·m), a linear Lie morphism into fields with Kirillov's
-- bracket. With Mathlib's bracket the same map reverses brackets.
#check bracket_linear_fields

-- Example 3.26 (p. 36). For the linear action the infinitesimal field associated
-- to A is x ↦ Ax. Reversing Mathlib's bracket gives x ↦ A(Bx)−B(Ax).
#check bracket_linear_fields

-- Proposition 3.27 (p. 36). The orbit map for left multiplication at g is
-- h ↦ hg. Its derivative at 1 gives the right-invariant extension of x.
#check rightInvariantField
#check rightInvariantField_mul
#check rightInvariantField_one

-- Corollary 3.28 (p. 36). Evaluation at 1 determines a right-invariant field.
-- Inversion pulls the left-invariant extension back to the right-invariant
-- extension of the negative velocity. Hence the usual vector-field bracket
-- on right-invariant fields has the opposite sign to the tangent bracket.
-- Kirillov reverses the vector-field bracket, giving the claimed identification.
#check rightInvariantField_eq_extension
#check inversion_at_one
#check inversion_pullback
#check rightInvariant_bracket
#check mulInvariantVector_mlieBracket

/-! ### 3.6. Stabilizers and the center -/

-- Theorem 3.29 (p. 37). The point stabilizer Gₘ is closed. Statement only for
-- the Lie structure: Lie(Gₘ) is the kernel of x ↦ ρ∗(x)(m), the orbit map
-- G/Gₘ → M is an immersion, and Tₘ(Gm) ≃ Lie(G)/Lie(Gₘ) as vector spaces.
#check isClosed_point_stabilizer
#check LinearMap.quotKerEquivRange

-- Corollary 3.30 (p. 37). The kernel of a continuous homomorphism to a Hausdorff
-- group is closed. Statement only for Lie(ker f)=ker(df₁), the induced immersion,
-- and its smooth inverse onto an embedded image.
example {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [T1Space H] (f : G →* H) (hf : Continuous f) : IsClosed (f.ker : Set G) :=
  (isClosed_singleton (x := (1 : H))).preimage hf
#check LieHom.quotKerEquivRange

-- Corollary 3.31 (p. 37). A vector stabilizer in a continuous representation
-- is closed. Statement only for the embedded subgroup and its tangent algebra {x | x·v=0}.
#check isClosed_point_stabilizer
#check CatLib.RepresentationTheory.FunctionTangent.action_apply

-- Example 3.32 (p. 37). For the stabilizer of a bilinear form B, the
-- infinitesimal condition is B(Xv,w)+B(v,Xw)=0 for every v,w. Statement only
-- for identifying this subspace with the tangent Lie algebra of the stabilizer.
#check LinearMap.IsSkewAdjoint
#check CatLib.RepresentationTheory.FunctionTangent.action_bilinear

-- Example 3.33 (p. 38). Statement only for the group-to-algebra identifications.
-- The Lie algebra of Aut(A) of a finite-dimensional associative algebra is Der(A),
-- i.e. linear D with D(ab)=D(a)b+aD(b). For a finite-dimensional Lie algebra
-- replace the associative multiplication by the Lie bracket in both conditions.
#check Derivation
#check LieDerivation
#check CatLib.RepresentationTheory.FunctionTangent.action_bilinear

-- Definition 3.34 (p. 38). The center is the Lie ideal of elements commuting with all x.
#check LieAlgebra.center

-- Theorem 3.35 (p. 38). The group center is the closed centralizer of the whole
-- group. Statement only for the embedded Lie structure and Lie(Z(G))=Z(Lie(G))
-- when G is connected. At the algebra level the center is ker(ad).
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] :
    IsClosed (Subgroup.center G : Set G) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer _
#check LieDerivation.ad_ker_eq_center

/-! ### 3.7. Campbell–Hausdorff formula -/

-- Theorem 3.36 (p. 39). Statement only in general. If [x,y]=0 then
-- exp(x+y)=exp(x)exp(y)=exp(y)exp(x). For commuting matrices the equality follows
-- directly from the exponential series.
#check Matrix.exp_add_of_commute

-- Theorem 3.37 (p. 39). Statement only. Near (0,0), log(exp x exp y) is a
-- convergent sum of universal homogeneous Lie polynomials. Its first terms are
-- x+y + [x,y]/2 + ([x,[x,y]]+[y,[y,x]])/12.

-- Corollary 3.38 (p. 39). Statement only, with a local qualification. The
-- bracket determines the *local* group law in exponential coordinates. Different
-- connected groups can have that same law; the global choices are in Corollary 3.43.

/-! ### 3.8. Fundamental theorems of Lie theory -/

-- Example 3.39 (p. 40). The identity Lie algebra map from Lie(ℝ/ℤ) to Lie(ℝ)
-- cannot integrate: exponential naturality would require a lift returning t for
-- every representative t, whereas 1 and 0 represent the same point.
example : ¬ ∃ f : AddCircle (1 : ℝ) → ℝ, ∀ t : ℝ, f (t : AddCircle (1 : ℝ)) = t := by
  rintro ⟨f, hf⟩
  have h := hf 1
  rw [AddCircle.coe_period] at h
  have hzero := hf 0
  rw [AddCircle.coe_zero] at hzero
  linarith

-- Theorem 3.40 (p. 40). Statement only. Inside a fixed real or complex Lie group,
-- H ↦ Lie(H) is a bijection between connected immersed Lie subgroups and Lie
-- subalgebras of Lie(G). Embeddedness cannot be required (see Example 2.13).

-- Theorem 3.41 (p. 40). Statement only. For a connected simply connected source,
-- every Lie algebra morphism integrates to a unique Lie group morphism. Here both
-- groups are modeled on finite-dimensional real vector spaces without boundary.
section Integration
variable {E E' G G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [CompleteSpace E']
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℝ, E') ∞ G']
    [T2Space G] [T2Space G'] [SimplyConnectedSpace G]
local instance : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (by simp)
#check (∀ φ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E') G',
    ∃! F : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ G G', IntegratesLieHom F φ)
end Integration

-- Theorem 3.42 (p. 40, Lie's third theorem). Statement only. Every finite-dimensional
-- real or complex Lie algebra is isomorphic over its field to the tangent Lie
-- algebra of a Lie group over that field.

-- Corollary 3.43 (p. 41). Statement only. For each such algebra there is a unique
-- connected simply connected integrating group up to isomorphism. Every connected
-- integration is its quotient by a discrete central subgroup.
#check discrete_normal_le_center
#check Subgroup.isQuotientCoveringMap
-- For a simply connected covering homomorphism the discrete central
-- subgroup is canonically identified, up to the choice of loop convention.
#check covering_kernel
-- Corollary 3.44 (p. 41). Statement only. The Lie functor gives an equivalence
-- from connected simply connected Lie groups to finite-dimensional Lie algebras
-- over ℝ or ℂ (choose the same field on both sides).

-- Ado's theorem, invoked on p. 41 (statement only). Every finite-dimensional
-- Lie algebra over ℝ or ℂ admits a faithful finite-dimensional representation.
-- When its center is zero the adjoint representation already works.
#check LieDerivation.injective_ad_of_center_eq_bot

-- Remark 3.45 (p. 41). The subgroup correspondence can alternatively be deduced
-- from the integration theorem. The proof in the opposite direction integrates the
-- graph subalgebra of the proposed morphism in G₁ × G₂.

-- Theorem 3.46 (p. 42, Frobenius). Statement only. A smooth constant-rank
-- distribution D is locally tangent to integral submanifolds through all points
-- iff the bracket of any two local smooth sections of D is again a section of D.

-- Theorem 3.47 (p. 42). Statement only. For such an integrable distribution each
-- point belongs to a unique maximal connected immersed integral manifold, which
-- contains every connected integral manifold through that point.

-- Lemma 3.48 (pp. 42–43). Statement only. Translate a subalgebra h ⊂ Lie(G) by
-- right translations to obtain D. For sufficiently small neighborhoods U of 0 in h
-- chosen as exponential charts, exp(U)g is a local integral manifold through g.
#check rightInvariantField_mul

/-! ### 3.9. Complex and real forms -/

-- Definition 3.49 (p. 43). Complexification is extension of scalars. Mathlib
-- puts the scalar factor first, ℂ ⊗[ℝ] g, and extends brackets by complex bilinearity.
#check LieAlgebra.ExtendScalars.bracket_tmul

-- Example 3.50 (p. 43). Every complex matrix splits uniquely as u+i v with
-- u and v skew-Hermitian. Complexifying the inclusion yields the Lie algebra
-- isomorphism from ℂ ⊗[ℝ] u(n) to gl(n,ℂ).
#check complexTensor_decompose
example (n : Type*) [Fintype n] [DecidableEq n] :
    Function.Bijective (fun p : skewAdjoint (Matrix n n ℂ) × skewAdjoint (Matrix n n ℂ) ↦
      (p.1 : Matrix n n ℂ) + Complex.I • (p.2 : Matrix n n ℂ)) :=
  bijective_skewAdjoint_decomposition
attribute [local instance 100] LieRing.ofAssociativeRing in
open scoped TensorProduct in
noncomputable example (n : Type*) [Fintype n] [DecidableEq n] :
    (ℂ ⊗[ℝ] skewAdjointLie (A := Matrix n n ℂ)) ≃ₗ⁅ℂ⁆ Matrix n n ℂ :=
  complexifySkewAdjointEquiv

-- Definition 3.51 (p. 43). A real form of a connected complex Lie group G is a
-- closed real Lie subgroup K for which Lie(K) is a real form of Lie(G).
-- Statement only for existence. Every real form of Lie(G) integrates
-- to one of G when G is simply connected.

-- Example 3.52 (p. 43). Statement only. SU(n) is a compact real form of SLₙ(ℂ).
-- The Lie algebra real form is proved in all ranks by complexifying traceless skew-Hermitian
-- matrices. The compact Lie subgroup and its manifold tangent identification remain.
#check complexifySpecialUnitaryEquiv

/-! ### 3.10. Example: so(3,ℝ), su(2), and sl(2,ℂ) -/

-- Equations (3.19)–(3.20) (p. 44). The coordinate-axis generators have cyclic
-- relations [Jₓ,Jᵧ]=J𝓏, [Jᵧ,J𝓏]=Jₓ, [J𝓏,Jₓ]=Jᵧ. Their integral entries let us
-- check all three brackets before extension to ℝ.
example :
    let Jx : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
    let Jy : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
    let Jz : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
    Jx * Jy - Jy * Jx = Jz ∧ Jy * Jz - Jz * Jy = Jx ∧ Jz * Jx - Jx * Jz = Jy := by
  decide

-- Equations (3.21)–(3.24) (p. 44). The three skew-Hermitian generators iσⱼ
-- have cyclic brackets [iσ₁,iσ₂]=−2iσ₃. The standard complex generators
-- e=E₁₂, f=E₂₁, h=diag(1,−1) satisfy [e,f]=h, [h,e]=2e, [h,f]=−2f.
example :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    X * Y - Y * X = (-2 : ℂ) • Z ∧ Y * Z - Z * Y = (-2 : ℂ) • X ∧
      Z * X - X * Z = (-2 : ℂ) • Y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;> ring

example :
    let e : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    let f : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
    let h : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    e * f - f * e = h ∧ h * e - e * h = (2 : ℤ) • e ∧
      h * f - f * h = (-2 : ℤ) • f := by decide
#check IsSl2Triple

-- The invariant symmetric bilinear form is −tr(xy). It is positive definite on
-- the compact real algebras: the Jⱼ and the iσⱼ are respectively orthogonal of
-- squared length 2. On sl₂, (h,h)=−2 and (e,f)=(f,e)=−1 with all other
-- entries zero. Symmetry follows by cyclicity of trace.
#check Matrix.trace_mul_comm

-- Equations (3.25)–(3.27) (p. 45). Statement only. The real Lie isomorphism
-- su(2) → so(3,ℝ) sends iσⱼ to −2Jⱼ and integrates to the double cover
-- SU(2) → SO(3). After complexification, iσ₁ ↦ i(e+f), iσ₂ ↦ e−f, iσ₃ ↦ ih.
-- Thus so(3,ℂ) ≃ sl₂(ℂ) sends Jₓ ↦ −i(e+f)/2, Jᵧ ↦ (f−e)/2, J𝓏 ↦ −ih/2.
#check suTwo_mem_iff

end Chapter03

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
