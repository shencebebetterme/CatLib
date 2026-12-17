/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:47:56 +08:00
-/
module

public import CatLib.LieTheory.RotationRadical
public import CatLib.LieTheory.AdjointInterpolation

import CatLib.LieTheory.BracketSeries
import CatLib.LieTheory.DerivedNilpotent
import CatLib.LieTheory.InvariantFlag
import CatLib.LieTheory.SimpleSlTwo
import CatLib.LieTheory.TriangularMatrices

public import CatLib.LieTheory.EnvelopingAlgebra.Commutator
public import CatLib.LieTheory.EnvelopingAlgebra.Factorization
import CatLib.LieTheory.EnvelopingAlgebra.PrincipalSymbol
import CatLib.RepresentationTheory.Chevalley
import CatLib.LieTheory.SolvableSeries
import CatLib.LieTheory.SpecialLinear
import CatLib.LieTheory.PerfectSpecialLinear
import CatLib.LieTheory.TraceCriterion
import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory

section Chapter05

/-! # Chapter 5. Structure Theory of Lie Algebras

The structure results use finite-dimensional real or complex Lie algebras.
The enveloping algebra itself and its modules need not be finite-dimensional. -/

/-! ### §5.1. Universal enveloping algebra -/

-- Definition 5.1 (pp. 71–72). In the tensor algebra impose
-- ι(x)ι(y) − ι(y)ι(x) = ι([x,y]). The result is a unital associative algebra.
#check UniversalEnvelopingAlgebra
#check UniversalEnvelopingAlgebra.Rel.lie_compat

-- Example 5.2 (p. 72). For abelian L, U(L) is the symmetric
-- algebra on L. Choosing a basis yields a polynomial algebra in dim L variables.
#check abelianEnvelopingEquiv
#check SymmetricAlgebra.equivMvPolynomial

-- Example 5.3 (p. 72). For sl₂ the relations are ef−fe=h, he−eh=2e,
-- hf−fh=−2f. The printed first relation repeats ef. The bracket data below
-- gives the corrected relation in U(sl₂) via the canonical Lie homomorphism.
#check IsSl2Triple.lie_e_f
#check UniversalEnvelopingAlgebra.ι

-- Theorem 5.4 (p. 72). Lie homomorphisms from L to an associative algebra
-- with commutator bracket correspond bijectively to algebra maps from U(L).
#check UniversalEnvelopingAlgebra.lift

-- Corollary 5.5 (p. 72). Apply the equivalence with A = End(V) to pass
-- between L-actions and U(L)-module structures. Restricting to the generators
-- recovers the original action.
#check UniversalEnvelopingAlgebra.lift_ι_apply

-- Example 5.6 (p. 72). The Casimir ef+fe+h²/2 commutes with the generators
-- and thus lies in the center of U(sl₂). The checked calculation doubles the
-- Casimir, clearing the denominator. By Schur it acts by scalars on irreducibles.
#check doubledCasimir_commutes

-- Proposition 5.7 (p. 73). The adjoint action extends to derivations of U(L)
-- by x·a = ι(x)a − aι(x). Vanishing of these commutators characterizes the center.
-- A linear derivation is determined by its values on the generators.
#check enveloping_mem_center_iff
#check enveloping_derivation_ext

/-! ### §5.2. Poincaré–Birkhoff–Witt theorem -/

-- Equation (5.4), p. 73. The filtered piece Uₚ is spanned by words of length ≤ p.
#check envelopingFiltration

-- Proposition 5.8 (pp. 73–74). Multiplication adds the bounds on word length.
-- The Leibniz rule lowers the bracket bound to p+q−1. Swapping adjacent
-- generators changes a word by a lower-degree term, so ordered words span.
#check mul_mem_envelopingFiltration
#check lie_mem_envelopingFiltration
#check envelopingWord_sub_mem_of_perm
#check orderedWords_span

-- Corollary 5.9 (p. 74). Each filtered piece of a finite-dimensional Lie algebra
-- is finite-dimensional even though the enveloping algebra can be infinite-dimensional.
#check finite_envelopingFiltration

-- Corollary 5.10 (p. 74). Homogeneous products in gr U(L) commute.
-- In total degree zero the two products are already equal in U(L).
-- In positive degree they agree modulo U_{p+q−1}.
#check enveloping_degree_zero_commute
#check enveloping_product_classes_commute

-- Theorem 5.11 (p. 74). Acting on the empty word recovers the ordered
-- word itself, proving linear independence. Reindexing by exponent vectors
-- gives the filtered basis and, without the degree bound, a basis of U(L).
#check orderedWords_linearIndependent
#check PBW.indexEquiv
#check filteredPBW
#check envelopingBasis

-- Theorem 5.12 (pp. 74–75). The symbol map
-- Sym(L) → gr U(L) is a graded-algebra isomorphism, sending each product of p
-- vectors to its class modulo Uₚ₋₁.
-- Use the inverse map degree by degree. Its kernel on F p is the preceding
-- filtered piece, including zero below the unit. It sends each word to its
-- symmetric product and takes filtered multiplication to multiplication in Sym.
#check PBW.gradedEquiv
#check PBW.gradedEquiv_apply
#check PBW.symbol_word
#check PBW.symbol_mul
#check enveloping_product_classes_commute

-- Corollary 5.13 (p. 75). The canonical Lie homomorphism L → U(L) is injective.
-- The degree-one proof works whenever the underlying module over the base
-- ring is free, with no bound on the rank or on the characteristic.
#check UniversalEnvelopingAlgebra.ι_injective

-- Corollary 5.14 (p. 75). For two subalgebras complementary as vector
-- spaces, multiplication gives a linear isomorphism U(L₁)⊗U(L₂) ≃ U(L).
-- Order the first basis before the second. This works in finite dimension
-- even if the two subalgebras do not commute.
#check envelopingProductMap_tmul
#check envelopingFactorization

-- Corollary 5.15 (p. 75). U(L) has no zero divisors. Nonzero top symbols
-- multiply to a nonzero element of the symmetric algebra.
#check PBW.exists_symbol_ne_zero
#check PBW.noZeroDivisors

-- Theorem 5.16 (p. 75). Statement only. In characteristic zero, averaging a
-- degree-p word over all p! orderings induces an L-module isomorphism Sym(L) ≃ U(L).
#check envelopingWord_sub_mem_of_perm

/-! ### §5.3. Ideals and commutant -/

-- Lemma 5.17 (p. 75). For a Lie homomorphism f, the kernel is an ideal,
-- the image is a subalgebra, and f identifies the quotient by the kernel with the image.
#check LieHom.quotKerEquivRange

-- Lemma 5.18 (p. 75). Intersections, sums, and bracket spans of ideals are
-- ideals. Mathlib uses ⊓, ⊔, and ⁅I,J⁆ respectively; the latter has the stated linear span.
#check LieSubmodule.lieIdeal_oper_eq_linear_span

-- Definition 5.19 (p. 76). The commutant [L,L] is the linear span of all brackets.
#check LieAlgebra.coe_derivedSeries_one_eq

-- Lemma 5.20 (p. 76). The derived ideal is the least ideal giving an abelian quotient.
#check abelian_quotient_iff_derived_le

-- Example 5.21 (p. 76). Over ℝ or ℂ, [glₙ,glₙ]=slₙ and [slₙ,slₙ]=slₙ.
-- Opposite matrix units give diagonal differences. Bracketing with
-- those differences gives twice each off-diagonal unit.
#check LieAlgebra.matrix_trace_commutator_zero
#check specialLinear_perfect
#check mem_matrix_derived_iff_trace_zero_charZero

/-! ### §5.4. Solvable and nilpotent Lie algebras -/

-- Definition 5.22 (p. 76). Start the derived series at the whole algebra and
-- replace each term D by [D,D].
#check LieAlgebra.derivedSeries
#check LieAlgebra.derivedSeriesOfIdeal_succ

-- Proposition 5.23 (p. 76). Termination of the derived series is equivalent
-- to a finite subnormal series with abelian quotients and to vanishing of all
-- balanced binary brackets of depth n for some n.
#check LieAlgebra.abelian_iff_derived_one_eq_bot
#check solvable_iff_bracket_filtration
#check solvable_iff_balancedLieBrackets

-- Definition 5.24 (p. 76). Solvability means some derived-series term is zero.
#check LieAlgebra.isSolvable_iff

-- Definition 5.25 (p. 77). The lower central series repeatedly brackets with
-- the whole algebra. On a Lie algebra take its adjoint module M = L.
#check LieModule.lowerCentralSeries_succ

-- Proposition 5.26 (p. 77). The following conditions are equivalent.
-- the lower central series terminates iff there is a finite ideal chain
-- L = a₀ ⊇ ⋯ ⊇ aₖ = 0 with [L,aᵢ] ⊆ aᵢ₊₁, iff every sufficiently long
-- left-nested bracket vanishes.
#check nilpotent_iff_central_filtration
#check nilpotent_iff_nested

-- Definition 5.27 (p. 77). Nilpotency means the lower central series reaches zero.
#check LieModule.isNilpotent_iff

-- Example 5.28 (p. 77). The commutator of upper triangular matrices
-- has zero diagonal. Each further bracket with a strictly upper triangular
-- matrix increases the minimum distance from the diagonal.
#check triangularMatrixLie
#check upperTriangular_isSolvable
#check strictlyUpperTriangular_isNilpotent

-- Theorem 5.29 (pp. 77–78). Solvability and nilpotency pass to subalgebras and
-- quotients and can be checked after complexification. Nilpotency implies
-- solvability. An extension with solvable kernel and solvable quotient is solvable.
#check isSolvable_of_ker
#check isNilpotent_tensorProduct_iff
#check Function.Injective.lieAlgebra_isNilpotent
#check Function.Surjective.lieAlgebra_isNilpotent
#check LieAlgebra.isSolvable_tensorProduct_iff
#check Function.Injective.lieAlgebra_isSolvable
#check Function.Surjective.lieAlgebra_isSolvable
#check LieAlgebra.isSolvable_of_isNilpotent

/-! ### §5.5. Lie's and Engel's theorems -/

-- Theorem 5.30 (p. 78). A finite-dimensional complex representation of
-- a solvable Lie algebra admits a common upper triangularizing basis.
-- Extend an adapted basis of a maximal proper submodule by one vector.
#check exists_upperTriangular_basis

-- Proposition 5.31 (p. 78). A nonzero complex module for a solvable Lie algebra
-- has a common eigenvector. Mathlib supplies a linear functional χ with nonzero
-- simultaneous χ-weight space.
#check LieModule.exists_nontrivial_weightSpace_of_isSolvable

-- Corollary 5.32 (p. 79). Irreducibles of a solvable complex algebra have
-- dimension one. The initial segments of an adapted adjoint basis span
-- a full flag of ideals. The derived algebra acts by nilpotent operators
-- on every finite-dimensional module, including itself.
#check CatLib.RepresentationTheory.finrank_eq_one_of_isSolvable_of_isIrreducible
#check exists_ideal_flag_basis
#check isNilpotent_toEnd_of_mem_derived
#check isSolvable_iff_isNilpotent_derived

-- Theorem 5.33 (p. 79). A Lie algebra of nilpotent endomorphisms admits a
-- common strictly upper triangular basis. The checked form of Engel gives
-- a finite lower central filtration on V; refining it gives the basis.
#check LieModule.isNilpotent_iff_forall'

-- Theorem 5.34 (p. 79). Engel's criterion for L itself uses ad(x) on L for every x.
#check LieAlgebra.isNilpotent_iff_forall

/-! ### §5.6. The radical. Semisimple and reductive algebras -/

-- Definition 5.35 (p. 80). Kirillov defines semisimple by absence of nonzero
-- solvable ideals. In characteristic zero this agrees with the direct-sum
-- definition named IsSemisimple in Mathlib.
#check LieAlgebra.hasTrivialRadical_iff_no_solvable_ideals

-- Definition 5.36 (p. 80). A simple Lie algebra is nonabelian and has no
-- ideals other than zero and itself.
#check LieAlgebra.IsSimple

-- Lemma 5.37 (p. 80). A simple Lie algebra has trivial solvable radical.
section
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSimple K L]
#synth LieAlgebra.HasTrivialRadical K L
end

-- Example 5.38 (p. 80). The adjoint sl₂(ℂ)-module is irreducible.
-- In dimension three a nontrivial splitting into complementary ideals
-- would have an abelian summand, excluded by the Killing form.
#check finrank_slTwo
#check slTwo_isSimple ℂ
#check slTwo_adjoint_irreducible ℂ

-- Proposition 5.39 (p. 80). The radical is the unique largest solvable ideal.
-- Its solvability uses the Noetherian hypothesis satisfied in finite dimension.
#check LieAlgebra.radicalIsSolvable
#check LieAlgebra.LieIdeal.solvable_iff_le_radical

-- Theorem 5.40 (p. 81). L/rad(L) has trivial solvable radical.
-- Conversely a solvable ideal I whose quotient has trivial radical equals rad(L).
#check quotient_radical_hasTrivialRadical
#check eq_radical_of_quotient_hasTrivialRadical

-- Theorem 5.41 (p. 81). Statement only. In characteristic zero, the radical
-- admits a complementary semisimple Lie subalgebra. The sum is direct as vector
-- spaces and is a semidirect sum as Lie algebras.
#check quotient_radical_hasTrivialRadical

-- Example 5.42 (p. 81). For rotations acting on translations the semidirect
-- bracket has translation component A₁b₂−A₂b₁ and rotation component [A₁,A₂].
-- The rotation projection has the translation ideal as kernel and radical.
-- The group written here is the orientation-preserving Euclidean group of ℝ³.
#check LieAlgebra.SemiDirectSum.lie_eq_mk
#check radical_rotation_semidirect
#check eq_radical_of_quotient_hasTrivialRadical

-- Theorem 5.43 (p. 81). Every solvable ideal, in particular the radical,
-- acts by scalars on an irreducible complex module. Consequently its brackets
-- with L act trivially.
#check CatLib.RepresentationTheory.scalar_action_of_solvable_ideal
#check CatLib.RepresentationTheory.solvableIdeal_bracket_acts_trivially

-- Definition 5.44 (p. 82). Reductivity means rad(L) equals the center;
-- equivalently the quotient by the center is semisimple in the book's setting.
#check LieAlgebra.HasCentralRadical

/-! ### §5.7. Invariant bilinear forms and semisimplicity of classical Lie algebras -/

-- Lemma 5.45 (p. 82). For an invariant bilinear form, the orthogonal space
-- to an ideal is an ideal, including the radical of the form when the ideal is L.
-- Mathlib tests B(i,x) = 0. For the book's condition B(x,i) = 0 use the flipped form.
#check LieAlgebra.InvariantForm.orthogonal

-- Example 5.46 (p. 82). The defining representation of glₙ gives tr(XY).
-- Cyclicity makes it symmetric and yields tr([X,Y]Z) = tr(X[Y,Z]).
#check Matrix.trace_mul_comm

-- Proposition 5.47 (p. 82). The form B(x,y)=tr(ρ(x)ρ(y)) is symmetric and invariant.
#check LieModule.traceForm_isSymm
#check LieModule.traceForm_lieInvariant

-- Theorem 5.48 (p. 83). On each irreducible subquotient over an algebraic
-- closure, [L,rad L] acts by zero. Hence every trace form annihilates
-- [L,rad L] over the original field. A nondegenerate one forces rad L = Z(L).
#check traceForm_solvableIdeal_bracket
#check traceForm_radical_bracket
#check hasCentralRadical_of_nondegenerate_traceForm

-- Theorem 5.49 (p. 83). The traceless matrix algebra over ℂ is semisimple.
#check specialLinear_semisimple
#check realOrthogonal_isSemisimple
-- Statement only for the remaining classical cases and decompositions. All
-- classical Lie algebras in §2.7 are
-- reductive. Over K = ℝ or ℂ, slₙ(K), soₙ(K) for n > 2, and sp₂ₙ(K) are semisimple,
-- as is suₙ over ℝ. The decompositions glₙ = K·I ⊕ slₙ and uₙ = iℝ·I ⊕ suₙ
-- exhibit their one-dimensional centers for n ≥ 1.

/-! ### §5.8. Killing form and Cartan's criterion -/

-- Definition 5.50 (p. 83). The Killing form uses the adjoint representation.
-- For an ideal, it is the restriction of the ambient Killing form.
#check killingForm_apply_apply
#check LieIdeal.killingForm_eq

-- Example 5.51 (pp. 83–84). In the basis (e,h,f) the nonzero entries are
-- K(h,h)=8 and K(e,f)=K(f,e)=4. Check the traces of the displayed adjoint matrices.
example :
    let e : Matrix (Fin 3) (Fin 3) ℤ := !![0,-2,0; 0,0,1; 0,0,0]
    let h : Matrix (Fin 3) (Fin 3) ℤ := !![2,0,0; 0,0,0; 0,0,-2]
    let f : Matrix (Fin 3) (Fin 3) ℤ := !![0,0,0; -1,0,0; 0,2,0]
    (h * h).trace = 8 ∧ (e * f).trace = 4 ∧ (f * e).trace = 4 := by decide

-- Theorem 5.52 (p. 84). Cartan's criterion in characteristic zero.
-- The Killing orthogonal of [L,L] equals rad L. In particular the Killing
-- form vanishes on L × [L,L] exactly when L is solvable.
#check LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero
#check radical_eq_killingCompl_derived
#check isSolvable_iff_killingForm_apply_lie_eq_zero

-- Theorem 5.53 (p. 84). The radical vanishes exactly when the Killing form
-- is nondegenerate. IsKilling expresses nondegeneracy.
#check LieAlgebra.hasTrivialRadical_iff_isKilling

-- Theorem 5.54 (p. 84). The commuting nilpotent and semisimple parts of A are
-- unique. For Aₛ semisimple part, ad(Aₛ) is the semisimple part of ad(A);
-- both ad(Aₛ) and ad(conjSpec(Aₛ)) are polynomials in ad(A) vanishing at zero.
-- Conjugation here acts on eigenvalues on each eigenspace. See 5.59–5.61
-- for the decomposition and the polynomial identities.
#check Module.End.isNilpotent_isSemisimple_unique

-- Lemma 5.55 (p. 84). If tr(xy)=0 for x∈[L,L] and y∈L, then the defining
-- matrix representation has zero trace form on [L,L] × [L,L]. The criterion
-- below works for any faithful finite-dimensional representation in characteristic zero.
#check isSolvable_of_derived_traceForm_eq_zero

/-! ### §5.9. Jordan decomposition -/

-- Definition 5.56 (p. 85). Nilpotence means some power is zero. A semisimple
-- operator admits an invariant complement to every invariant subspace.
#check IsNilpotent
#check Module.End.isSemisimple_iff

-- Lemma 5.57 (p. 85). Over ℂ a semisimple operator is diagonalizable and conversely.
-- Restrictions to invariant subspaces and the induced quotient maps remain semisimple.
-- Commuting semisimple operators have semisimple sum; commuting nilpotents have
-- nilpotent sum. The checked implications include diagonalizability and restriction.
#check Module.End.IsSemisimple.iSup_eigenspace_eq_top
#check Module.End.IsSemisimple.restrict
#check Module.End.IsSemisimple.add_of_commute
#check Commute.isNilpotent_add

-- Remark 5.58 (p. 85). Over ℝ, a semisimple operator may have nonreal
-- eigenvalues. Restriction, quotient, and the commuting-sum conclusions still hold.

-- Theorem 5.59 (pp. 85–86). Every finite-dimensional endomorphism over ℂ has
-- a unique commuting decomposition into nilpotent and semisimple terms, both
-- in the one-generator polynomial algebra K[A].
#check Module.End.exists_isNilpotent_isSemisimple
#check Module.End.isNilpotent_isSemisimple_unique

-- Theorem 5.60 (p. 86). The adjoint of the semisimple part is a polynomial in
-- ad(A) and gives its semisimple part. The checked membership states polynomiality.
-- On End(V), evaluating at the identity operator shows this polynomial has constant term zero.
#check LieAlgebra.ad_mem_adjoin_of_isSemisimple
#check LieAlgebra.ad_isSemisimple_of_isSemisimple

-- Theorem 5.61 (pp. 86–87). Let S preserve the eigenspaces
-- of Aₛ and act by the conjugate eigenvalue on each. There exists Q ∈ tℂ[t]
-- with ad(S) = Q(ad(A)), obtained by interpolation on differences of eigenvalues.
#check LieAlgebra.ad_mem_adjoin_of_isSemisimple

#check adjoint_conjugate_interpolation

end Chapter05

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
