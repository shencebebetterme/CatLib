/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:44:23 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.StandardSlTwoWeights
import CatLib.LieTheory.HighestWeight.WeightReflection
public import CatLib.LieTheory.RotationRadical
public import CatLib.RepresentationTheory.CharacterNorm
public import CatLib.RepresentationTheory.SchurBlocks
public import CatLib.RepresentationTheory.MatrixCoefficientIndependence
public import CatLib.RepresentationTheory.UnitaryMatrixCoefficients
public import CatLib.LieTheory.SpecialUnitaryRealForm
public import CatLib.RepresentationTheory.CompactAveraging
public import CatLib.LieTheory.OneParameter
public import CatLib.LieTheory.RealLine
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.RepresentationTheory.TangentOrbit
public import CatLib.LieTheory.EnvelopingAlgebra.IndependentWords
public import Mathlib.LinearAlgebra.UnitaryGroup
public import CatLib.Analysis.SphericalLaplacian
public import CatLib.LieTheory.HighestWeight.VermaModule
public import CatLib.RepresentationTheory.Unitary
public import CatLib.LieTheory.Weights
public import CatLib.LieTheory.ScalarExtension
public import CatLib.LieTheory.SpecialLinear
public import CatLib.LieTheory.CompleteReducibility
import CatLib.RepresentationTheory.Chevalley
public import CatLib.RepresentationTheory.Eigenspace
public import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory CatLib.RepresentationTheory

section Chapter04

/-! # Chapter 4. Representations of Lie Groups and Lie Algebras

The default representations in this chapter are finite-dimensional and complex.
For a complex Lie group the book uses holomorphic representations. For a real Lie
group it uses smooth ones. Mathlib's `Representation` stores the algebraic action. -/

/-! ### §4.1. Basic definitions -/

-- Definition 4.1 (p. 49). A group acts by linear automorphisms, a Lie algebra by
-- endomorphisms preserving the bracket. Morphisms are linear maps commuting with the action.
#check Representation
#check ContMDiffMonoidMorphism
#check LieModule.toEnd
#check LieModuleHom

-- Remark 4.2 (p. 49). The vector-space map underlying an intertwiner satisfies f(gv) = g f(v).
#check Representation.IntertwiningMap.isIntertwining

-- Theorem 4.3 (p. 50). Statement only. Differentiation sends smooth (respectively
-- holomorphic) representations and intertwiners of G to representations and intertwiners
-- of Lie(G). For connected, simply connected G this functor is an equivalence.
-- For a connected quotient G = G̃/Z, the representation of G̃ descends exactly
-- when each element of the discrete central subgroup Z acts trivially. The algebraic
-- descent for the representation homomorphism is the quotient universal property.
#check QuotientGroup.lift
#check QuotientGroup.lift_comp_mk'
-- For representations of the real line, differentiating at zero gives
-- an equivalence of intertwining equations in any fixed dimension.
#check RealLine.intertwines_iff

-- Lemma 4.4 (p. 50). For N = Endℂ(V), a real Lie homomorphism extends uniquely
-- to a complex Lie homomorphism by a ⊗ x ↦ a • ρ(x). A complex-linear
-- map intertwines the extensions exactly when it intertwines the original actions.
#check liftLieBaseChange
#check liftLieBaseChange_unique
#check intertwines_liftLieBaseChange_iff

-- Example 4.5 (p. 50). Statement only. Restriction and differentiation identify the
-- categories of holomorphic SL₂(ℂ)-representations, smooth SU(2)-representations,
-- complex-linear sl₂(ℂ)-modules and complex representations of su(2).
-- The complexification of the traceless skew-Hermitian algebra supplies the concrete scalar extension.
#check complexifySpecialUnitaryEquiv (Fin 2)
#check liftLieBaseChange_unique
#check intertwines_liftLieBaseChange_iff

-- Remark 4.6 (p. 50). The finite-dimensional qualification in Example 4.5 matters
-- when comparing representations of the compact group and its complexification.

-- Example 4.7 (p. 50). Every group element acts as the identity in the trivial
-- representation. Its differentiated action is zero.
example {G : Type*} [Group G] (g : G) (z : ℂ) :
    Representation.trivial ℂ G ℂ g z = z := rfl

-- Example 4.8 (p. 50). The group acts on its Lie algebra by differentiating conjugation.
-- The Lie algebra action obtained from it sends x to [x, –].
#check LieAlgebra.ad

/-! ### §4.2. Operations on representations -/

-- Definition 4.9 (p. 51). A subrepresentation is a stable linear subspace.
#check Subrepresentation
#check LieSubmodule

-- p. 51. Statement only. For connected G, a subspace is G-stable iff it is Lie(G)-stable.
-- The representative-function tangent gives the forward implication algebraically.
#check FunctionTangent.action_mem
-- For the additive real line every invariant subspace is detected by
-- the derivative at zero, and conversely.
#check RealLine.stable_iff
-- Lemma 4.10 (p. 51). On the dual take the inverse transpose, on a direct sum
-- act componentwise, and on a tensor product act on both factors.
#check Representation.dual
#check Representation.prod
#check Representation.tprod

-- Example 4.11 (p. 51). The dual of the adjoint action is the coadjoint action.
example {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (x y : L) (φ : Module.Dual k L) : ⁅x, φ⁆ y = -φ ⁅x, y⁆ :=
  Module.Dual.lie_apply ..

-- Example 4.12 (p. 52). On Hom(V,W), g acts by A ↦ ρW(g)AρV(g)⁻¹.
-- Differentiating gives x·A = ρW(x)A − AρV(x). Take W = V for End(V).
#check Representation.linHom_apply
#check LieHom.lie_apply

-- Definition 4.13 (p. 52). Invariants are fixed by the group and annihilated by the Lie algebra.
-- Statement only for the comparison: these subspaces agree for connected G.
#check Representation.mem_invariants
#check LieModule.mem_maxTrivSubmodule
#check FunctionTangent.finite_range_of_vanish

-- Example 4.14 (p. 52). The invariants of Hom(V,W) are precisely the intertwiners.
-- Setting V = ℂ with trivial action identifies Wᴳ with Hom_G(ℂ,W).
#check Representation.invariantsEquivIntertwiningMap

-- Example 4.15 (p. 52). A group-invariant form satisfies B(gv,gw) = B(v,w).
-- The infinitesimal condition is B(xv,w) + B(v,xw) = 0.
#check LinearMap.BilinForm.lieInvariant

/-! ### §4.3. Irreducible representations -/

-- Definition 4.16 (p. 52). The only subrepresentations of an irreducible
-- representation are zero and the whole space, and these are distinct.
#check Representation.IsIrreducible
#check LieModule.IsIrreducible

-- Example 4.17 (p. 52). For n ≥ 1 the defining representation of SL(n,ℂ)
-- on ℂⁿ is irreducible. The invariant-subspace argument works over every field.
#check specialLinearGroup_standard_irreducible

-- Definition 4.18 (p. 53). A completely reducible representation is a direct sum
-- of irreducibles. Equivalently every subrepresentation has a complement.
#check Representation.IsSemisimpleRepresentation

-- Example 4.19 (p. 53). Smooth representations of (ℝ,+) are
-- t ↦ exp(tA). Isomorphism amounts to similarity of A. The representation is
-- completely reducible iff A is diagonalizable, and irreducible iff its dimension is one.
#check oneParameter_eq_exp
-- Differentiating at zero detects the intertwiners. For an isomorphism,
-- choose coordinates of equal dimension and take the intertwiner invertible.
-- The invariant subspaces agree, since a closed subalgebra containing
-- the generator contains each exponential and conversely contains the
-- derivative at zero if it contains the whole one-parameter group.
#check RealLine.intertwines_iff
#check RealLine.stable_iff
#check RealLine.invariantOrder
#check RealLine.diagonal_iff
#check RealLine.completely_reducible_iff
#check RealLine.irreducible_iff
#check Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative

-- Lemma 4.20 (p. 53). The eigenspaces of an intertwiner are stable. When the
-- intertwiner is diagonalizable their direct sum exhausts the representation.
#check eigenspaceSubrepresentation

-- Lemma 4.21 (p. 53). A central element acts by an intertwiner, so its
-- eigenspaces give this same decomposition when it acts diagonalizably.
#check Representation.IntertwiningMap.centralMul

-- Example 4.22 (p. 54). Flipping two identical tensor factors intertwines the diagonal
-- action. Statement only for the decomposition: for n ≥ 2 its ±1 eigenspaces
-- Sym²(ℂⁿ) and Λ²(ℂⁿ) are irreducible GL(n,ℂ)-modules.
#check Representation.TensorProduct.comm

/-! ### §4.4. Intertwining operators and Schur's lemma -/

-- Lemma 4.23 (p. 54). Between irreducibles an intertwiner is zero or invertible.
-- Over ℂ each endomorphism of a finite-dimensional irreducible is scalar.
#check Representation.IsIrreducible.bijective_or_eq_zero
#check Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed

-- Example 4.24 (p. 54). The centers of GLₙ and SLₙ consist of scalar matrices
-- satisfying the group's defining equations. For Uₙ the scalar has modulus one,
-- and for SUₙ its nth power is one. The Lie centers of glₙ,uₙ are ℂ·I,iℝ·I;
-- those of slₙ,suₙ are zero. Statement only for the unitary and orthogonal cases.
-- Correction to the SO table: for n ≥ 3 the center is {I} for odd n and {±I}
-- for even n, and the Lie center is zero. SO(2) itself is abelian.
#check Matrix.GeneralLinearGroup.center_eq_range_scalar
#check Matrix.SpecialLinearGroup.mem_center_iff
#check realOrthogonal_center_eq_bot
example {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : A * B = B * A := by
  obtain ⟨ha, hb, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hA
  obtain ⟨hc, hd, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd] <;> ring

-- Corollary 4.25 (p. 55). For V = ⊕ᵢ ℂⁿⁱ ⊗ Vᵢ with pairwise
-- inequivalent irreducibles Vᵢ, an intertwining endomorphism is uniquely
-- ⊕ᵢ Aᵢ ⊗ id with Aᵢ ∈ End(ℂⁿⁱ). Multiplicity one gives scalar blocks.
-- Use α i = Fin (n i) to index the copies of Vᵢ in the standard basis.
#check intertwiningBlock
#check schur_blocks
#check CatLib.SchurGenerators.fullyFaithful

-- Proposition 4.26 (p. 55). An irreducible finite-dimensional complex module
-- of an abelian group or abelian Lie algebra has dimension one. The Lie case
-- follows from solvability of an abelian algebra.
#check CatLib.RepresentationTheory.finrank_eq_one_of_isSolvable_of_isIrreducible
#check Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative

-- Example 4.27 (p. 55). The characters of ℝ are t ↦ exp(λt) for λ ∈ ℂ.
-- Those descending to ℝ/ℤ have λ = 2πik, k ∈ ℤ. The formula for the descended
-- family and the exhaustion of all differentiable characters are both checked here.
#check fourier_coe_apply
#check oneParameter_eq_exp
#check circle_character_eq_exp_int

/-! ### §4.5. Complete reducibility of unitary representations. Representations of finite groups -/

-- Definition 4.28 (p. 55). Unitarity requires a positive Hermitian product
-- preserved by every ρ(g), or, infinitesimally, a product making each ρ(x) skew-adjoint.
#check LinearIsometryEquiv.inner_map_map

-- Example 4.29 (p. 55). On functions on a finite G-set, coordinate permutation
-- preserves the sum of the coordinatewise Hermitian products.
example {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (f g : ι → ℂ) :
    (∑ i, star (f (σ i)) * g (σ i)) = ∑ i, star (f i) * g i :=
  Equiv.sum_comp σ (fun i => star (f i) * g i)

-- Theorem 4.30 (p. 56). Every finite-dimensional unitary group
-- representation is completely reducible: the orthogonal complement of an
-- invariant subspace is invariant.
#check unitaryRepresentation_semisimple

-- Theorem 4.31 (p. 56). Sum all translates of any positive Hermitian product B.
-- Reindexing by right multiplication proves invariance, and the identity term
-- preserves strict positivity. Dividing by the order of G is optional.
#check sumTranslatedInner
#check sumTranslatedInner_invariant

-- Theorem 4.32 (p. 56). Maschke's theorem gives complete reducibility over ℂ.
section
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V)
#synth Representation.IsSemisimpleRepresentation ρ
end

/-! ### §4.6. Haar measure on compact Lie groups -/

-- Definition 4.33 (p. 56). Right translation preserves the right Haar measure.
#check MeasureTheory.Measure.IsMulRightInvariant

-- Theorem 4.34 (pp. 56–57). Statement only. A Lie group has a right-invariant
-- orientation. On a compact group such an orientation determines a unique right-invariant
-- top form of integral one. For connected G this form is left-invariant and inversion
-- pulls it back with sign (−1)^dim G. On disconnected groups part (3) requires
-- orientation-preserving adjoint action: a reflection in O(2) reverses its Lie algebra.
-- The associated positive density remains bi-invariant.
#check abs_character_eq_one_of_compact
#check MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure

-- Lemma 4.35 (p. 57). A continuous character from a compact group into ℝˣ
-- has absolute value one at every group element.
#check abs_character_eq_one_of_compact

-- Theorem 4.36 (p. 57). On compact G the Haar probability measure is unique
-- and invariant under both translations and inversion. Here is uniqueness.
#check MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure

-- Remark 4.37 (p. 57). Normalized bi-invariant Haar measure exists on compact
-- Hausdorff topological groups as well. Choosing the full group as the compact
-- normalizing set gives mass one.
#check MeasureTheory.Measure.haarMeasure_self

-- Example 4.38 (p. 57). For T = 1 the quotient ℝ/Tℤ has total volume one.
-- The general formula distinguishes the period T from the Haar normalization.
#check AddCircle.volume_eq_smul_haarAddCircle

-- Example 4.39 (p. 57). Statement only. The normalized integral of a smooth
-- class function f on U(n) equals its integral on the diagonal torus with
-- density (1/n!) ∏_{i<j} |tᵢ−tⱼ|² relative to Haar probability on that torus.

-- Theorem 4.40 (p. 58). Averaging a positive Hermitian product
-- with Haar probability makes any finite-dimensional compact-group representation
-- unitary. Consequently it is completely reducible. Continuity of the orbit maps
-- makes every integrand continuous, and positivity near the identity gives definiteness.
#check integralTranslatedInner
#check integralTranslatedInner_invariant
#check compactRepresentation_semisimple

/-! ### §4.7. Orthogonality of characters and Peter–Weyl theorem -/

-- Theorem 4.41 (p. 58). Matrix coefficients of inequivalent
-- irreducibles are orthogonal in L²(G). For an irreducible unitary basis,
-- ⟨ρᵢⱼ,ρₖₗ⟩ = δᵢₖδⱼₗ / dim V.
#check integral_matrix_coefficients_eq_zero
#check integral_matrix_coefficients_self
#check integral_unitary_matrix_entries

-- Lemma 4.42 (p. 59). Haar-averaging A : V → W under
-- conjugation gives zero between inequivalent irreducibles, and gives
-- (tr A / dim V) id for an endomorphism of an irreducible.
#check haarAverageIntertwiner_eq_zero
#check haarAverageIntertwiner_self

-- Definition 4.43 (p. 59). The character is g ↦ tr(ρ(g)).
#check Representation.character

-- Lemma 4.44 (p. 59). Characters take the values 1 for the trivial line,
-- add under direct sums, multiply under tensor products, and are constant on
-- conjugacy classes. Duality evaluates the character at g⁻¹, which conjugates
-- its value for a unitary representation.
#check Representation.char_tensor
#check LinearMap.trace_prodMap'
#check Representation.char_conj
#check Representation.char_dual

-- Theorem 4.45 (pp. 59–60). Irreducible characters are orthonormal for Haar
-- probability. Taking the trace of the Haar projection counts intertwining operators.
#check isProj_haarProjection
#check haar_character_orthogonality
#check unitary_character_inv

-- Corollary 4.46 (p. 60). The character norm squared detects irreducibility
-- by the value 1. The inner product with an irreducible character gives that
-- irreducible's multiplicity. The norm-one criterion uses complete reducibility from 4.40.
-- For a finite direct sum of irreducibles the Haar pairing counts the isomorphic summands;
-- character invariance transports this count through a representation equivalence.
#check irreducible_iff_integral_character_norm_eq_one
#check integral_character_mul_character_inv
#check integral_character_directSum_multiplicity
#check Representation.char_iso

-- Theorem 4.47 (pp. 60–61). Sum over inequivalent irreducibles
-- of φ⊗v ↦ (g ↦ φ(ρ(g)v)) intertwines the two actions with left and right translations.
-- It is isometric on the algebraic direct sum when each V*⊗V product is divided by dim V.
-- In orthonormal bases a finite coefficient sum has its Haar inner product given by
-- the sum of coordinate pairings weighted by reciprocal dimensions.
#check integral_unitaryEntry_sum
-- Both translations can be checked before passing to L².
example {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (φ : Module.Dual ℂ V) (v : V) (a g b : G) :
    φ (ρ (a⁻¹ * g * b) v) = (φ.comp (ρ a⁻¹)) (ρ g (ρ b v)) := by
  simp [map_mul, Module.End.mul_apply]

-- Corollary 4.48 (p. 61). The matrix entries in chosen bases of any family of
-- pairwise inequivalent irreducibles are linearly independent. They are precisely the
-- images of a basis of the algebraic direct sum under the coefficient map.
#check linearIndependent_matrixCoefficients

-- Theorem 4.49 (p. 61). Statement only. Peter–Weyl extends the coefficient map
-- to a unitary isomorphism from the Hilbert direct sum of V*⊗V onto L²(G).
#check linearIndependent_matrixCoefficients
#check fourierBasis
#check hasSum_fourier_series_L2

-- Corollary 4.50 (p. 61). Statement only. The characters of inequivalent
-- irreducibles form a Hilbert basis of the conjugation-invariant subspace of L²(G).
-- Orthogonality holds for all compact groups. Completeness is checked on the circle.
#check haar_character_orthogonality
#check fourierBasis
#check circle_character_eq_exp_int

-- Example 4.51 (p. 61). For the circle, Peter–Weyl gives the Fourier basis
-- indexed by all integers. Its expansion converges in L² for every L² function.
#check fourierBasis
#check hasSum_fourier_series_L2

/-! ### §4.8. Representations of sl(2, ℂ) -/

-- Theorem 4.52 (p. 62). Every finite-dimensional complex sl₂-module is a
-- direct sum of irreducibles. Apply Weyl's theorem to the traceless matrix algebra.
section
local notation "sl₂" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
example (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule sl₂ V] [LieModule ℂ sl₂ V] : ComplementedLattice (LieSubmodule ℂ sl₂ V) := by
  have := specialLinear_semisimple (K := ℂ) (n := Fin 2)
  exact weyl_complete_reducibility ℂ sl₂ V
end

-- Remark 4.53 (p. 62). Section 6.3 gives an algebraic proof for semisimple Lie algebras.
-- Equation (4.5) fixes [e,f]=h, [h,e]=2e, [h,f]=−2f.
#check IsSl2Triple

-- Definition 4.54 (p. 62). The weight space V[λ] is the λ-eigenspace of ρ(h).
#check Module.End.eigenspace

-- Lemma 4.55 (p. 62). Bracketing with e raises weights by 2 and with f lowers
-- them by 2, by substituting the two adjoint weights in the following identity.
#check lie_weight_shift

-- Theorem 4.56 (p. 62). For the matrix Cartan generator diag(1,−1), the ordinary
-- eigenspaces form an internal direct sum of every finite-dimensional complex sl₂-module.
-- The integral weights already span, and eigenspaces for distinct scalars are independent.
#check slTwoCartan_spanningTriple
#check slTwo_integral_eigenspaces_span
#check slTwoCartan_isInternal

-- Lemma 4.57 (p. 63). A highest weight vector v of weight λ satisfies ev = 0.
-- With vₖ = fᵏv/k!, h acts by λ−2k, f vₖ=(k+1)vₖ₊₁ and e vₖ=(λ−k+1)vₖ₋₁
-- for k > 0. The checked formulas use the unscaled vectors fᵏv.
#check IsSl2Triple.HasPrimitiveVectorWith
#check IsSl2Triple.HasPrimitiveVectorWith.lie_h_pow_toEnd_f
#check IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f

-- Lemma 4.58 (p. 63). The Verma module presents the positive-root and Cartan
-- relations on the highest vector. A module generated by such a vector is its quotient
-- by the kernel of the induced map. In an irreducible module any nonzero vector is cyclic.
-- Statement only for the infinite free basis (vₖ)ₖ≥₀ of the sl₂ Verma module.
#check vermaQuotientEquiv
#check orderedWords_linearIndependent

-- Theorem 4.59 (p. 64). Statement only for classification. For each n ≥ 0 the
-- string v₀,…,vₙ of weights n,n−2,…,−n, with the preceding actions and f vₙ=0,
-- is simple. These modules are pairwise nonisomorphic and exhaust the finite-dimensional
-- irreducibles. Lean finds a highest vector, proves its weight n is natural, and shows that its
-- lowering string spans a finite simple for a spanning triple, has n+1 independent
-- elements and terminates in degree n+1. Constructing the models for every n remains.
#check slTwo_string_independent
#check slTwo_stringBasis
#check slTwo_string_finrank
#check IsSl2Triple.exists_hasPrimitiveVectorWith
#check IsSl2Triple.HasPrimitiveVectorWith.exists_nat
#check IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_ne_zero_of_eq_nat
#check IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_eq_zero_of_eq_nat

-- Theorem 4.60 (p. 65). The weights are integral, and opposite
-- weight spaces have equal dimensions. Correction to the displayed arrows:
-- for n ≥ 0, eⁿ : V[−n] → V[n] and fⁿ : V[n] → V[−n] are isomorphisms.
-- A finite simple for a spanning triple has a basis consisting of the lowering string.
#check slTwo_stringBasis
#check slTwo_eigenvalue_integral
-- Lowering is injective by induction on the number of raises until the
-- vector is killed. Apply the same argument to (−h,f,e) to get bijectivity.
#check lowering_injective_weight
#check lowering_bijective_weight
#check IsSl2Triple.HasPrimitiveVectorWith.exists_nat
#check IsSl2Triple.HasPrimitiveVectorWith.lie_h_pow_toEnd_f

/-! ### §4.9. Spherical Laplace operator and hydrogen atom -/

-- Lemma 4.61 (pp. 65–66). Statement only. Away from the origin in ℝ³,
-- Δ = ∂ᵣ² + (2/r)∂ᵣ + r⁻² Δₛ. Here Δₛ = Jₓ² + Jᵧ² + J_z² for the three
-- infinitesimal rotations. Separation of variables reduces a radial potential
-- to an ordinary differential equation for each angular eigenvalue.
#check CatLib.radialExtension_smul
#check CatLib.sphericalLaplacian_const

-- Lemma 4.62 (p. 66). For each orthogonal map of the ambient space the induced
-- pullback commutes with the spherical Laplacian. Take the inverse rotation for the left action.
#check CatLib.sphericalLaplacian_comp_linearIsometryEquiv

-- Lemma 4.63 (pp. 67–68). Statement only. Restrictions of polynomials of degree
-- ≤ n to S² have basis zᵖ(√(1−z²))^|k| exp(ikφ), with p ≥ 0, k ∈ ℤ,
-- p+|k| ≤ n. Thus the weight-2k space has dimension n+1−|k| for |k| ≤ n
-- (the text after (4.13) omits the absolute value in this dimension).

-- Theorem 4.64 (p. 68). Statement only. These polynomial restrictions decompose
-- as V₀ ⊕ V₂ ⊕ ⋯ ⊕ V₂ₙ; their spherical Laplacian eigenvalues are
-- −k(k+1), 0 ≤ k ≤ n, each of multiplicity 2k+1.
#check CatLib.sphericalLaplacian_const

-- Theorem 4.65 (p. 68). Statement only. Every smooth spherical Laplacian
-- eigenfunction on S² is a polynomial restriction. All eigenvalues are
-- −k(k+1), k ≥ 0, with multiplicity 2k+1.
#check CatLib.sphericalLaplacian_const

end Chapter04

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
