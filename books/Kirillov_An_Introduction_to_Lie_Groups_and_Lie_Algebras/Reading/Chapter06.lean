module

public import CatLib.LieTheory.RootSlTwo
public import CatLib.LieTheory.CompactKilling
public import CatLib.LieTheory.DetectingCasimir
public import CatLib.LieTheory.CartanHyperplanes

public import CatLib.LieTheory.RegularLocus

public import CatLib.LieTheory.Semisimple
public import CatLib.LieTheory.CompleteReducibility
public import CatLib.LieTheory.KillingSign
public import CatLib.LieTheory.Reductive
public import CatLib.LieTheory.EnvelopingAlgebra.Casimir
public import Mathlib.Algebra.Lie.CartanExists
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Derivation.Killing
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Chapter 6. Complex Semisimple Lie Algebras

The chapter works over ℂ in finite dimension unless it specifies a real form.
Write `H` for a Cartan subalgebra, `gα` for its α-root space, and `κ` for the Killing form.
-/

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory

section Chapter06

open LieAlgebra

/-! ## 6.1. Properties of semisimple Lie algebras -/

-- Proposition 6.1 (p. 89). A real Lie algebra is semisimple iff its complexification
-- is semisimple. The proof checks how the Killing determinant changes with the field.
#check semisimple_baseChange_iff

-- Remark 6.2 (p. 89). Statement only. A simple real algebra can acquire two simple
-- summands after complexification, as happens for a complex simple algebra viewed over ℝ.

-- Theorem 6.3 (p. 89). The κ-orthogonal ideal complements any ideal.
#check LieIdeal.isCompl_killingCompl

-- Corollary 6.4 (p. 89). Semisimplicity is the internal direct sum of nonabelian
-- simple ideals. Mathlib uses the independent family of all minimal nonzero ideals.
#check LieAlgebra.IsSemisimple
#check LieAlgebra.IsSemisimple.isSimple_of_isAtom

-- Corollary 6.5 (p. 89). The bracket ideal of a semisimple algebra is the whole algebra.
#check semisimple_commutator_eq_top

-- Proposition 6.6 (p. 90). Each ideal is itself the sum of a subset of the simple summands.
section
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [IsSemisimple K L]
example (I : LieIdeal K L) :
    ∃ S ⊆ {J : LieIdeal K L | IsAtom J}, I = sSup S := by
  apply (IsSemisimple.booleanGenerators K L).atomistic
  rw [IsSemisimple.sSup_atoms_eq_top]
  exact le_top
end

-- Corollary 6.7 (p. 90). Both an ideal and the quotient by it are semisimple.
#check semisimple_ideal
#check semisimple_quotient

-- Proposition 6.8 (p. 90). Every derivation is inner. Statement only for the group
-- conclusion. For connected G, Ad(G) ≅ G/Z(G) and Aut(g)/Ad(G) is discrete.
#check LieDerivation.IsKilling.exists_eq_ad

/-! ## 6.2. Relation with compact groups -/

-- Example 6.9 (p. 90). For skew-Hermitian X, tr(X²) = −tr(XᴴX) = −Σᵢⱼ |Xᵢⱼ|².
-- The equality case in this calculation says that X vanishes.
#check Matrix.trace_conjTranspose_mul_self_eq_zero_iff

-- Theorem 6.10 (p. 91). Statement only. For a compact real Lie group, g is reductive,
-- κ is negative semidefinite with kernel the center, and induces a negative definite form
-- on g/z(g). Conversely, negative definite κ realizes a real semisimple g as Lie(K) for compact K.
#check killingForm_nonpos_of_invariant_posDef
-- An invariant positive definite form gives central radical and exactly the center as the null space.
#check reductive_of_invariant_posDef
#check killingForm_self_eq_zero_iff_central
-- Remark 6.11 (p. 91). Statement only. Every connected integration of such a g is compact,
-- including the simply connected integration.
-- Lemma 6.12 (p. 91). Any invariant positive definite form makes κ negative
-- semidefinite. Applying this to κ itself shows that positive definiteness forces g = 0.
#check killingForm_nonpos_of_invariant_posDef
#check subsingleton_of_posDef_killingForm
-- Theorem 6.13 (p. 91). Statement only. A complex semisimple g is the complexification
-- of a compact real form, unique up to conjugacy. For any connected complex integration G,
-- the corresponding compact real group can be chosen inside G.
-- Example 6.14 (p. 91). Statement only. The compact forms of sl(n,ℂ) and SL(n,ℂ)
-- are respectively su(n) and SU(n).

/-! ## 6.3. Complete reducibility of representations -/

-- Weyl's unitary trick (p. 92) passes from a complex representation to the simply
-- connected compact group integrating a compact real form, where averaging gives complements.
-- Proposition 6.15 (p. 92). For symmetric invariant B, the quadratic Casimir is central
-- in U(g) and independent of the basis. Its defining tensor corresponds to the identity.
#check casimirOfBasis
#check casimirOfBasis_eq
#check casimirOfBasis_mem_center

-- Example 6.16 (p. 92). For the trace form on sl₂, the basis h,e,f has B-dual
-- h/2,f,e. The resulting Casimir is h²/2 + ef + fe.
#check doubledCasimir_commutes
-- Remark 6.17 (p. 92). In a simple complex algebra every invariant bilinear form is a
-- scalar multiple of κ. Multiplying the form by c rescales its Casimir by c⁻¹.
#check invariantForm_eq_smul_killingForm
#check smul_casimirOfBasis
-- Proposition 6.18 (pp. 92–93). For any nontrivial irreducible V there is
-- a central element of U(g) acting on V by a nonzero scalar and on the trivial module by zero.
-- The trace-form Casimir on the complementary ideal gives an equivariant operator that
-- is nonnilpotent and is killed by any map onto a trivial quotient.
#check exists_equivariant_of_nontrivial_action
#check exists_detecting_central_element
#check trace_traceCasimir
#check casimirOfBasis_mem_center
-- Remark 6.19 (p. 93). Statement only. The single Casimir for κ acts by a nonzero
-- scalar on every nontrivial irreducible V.
-- Theorem 6.20 (p. 93). Every invariant subspace of a finite-dimensional representation
-- of a semisimple Lie algebra has an invariant complement, in characteristic zero.
#check weyl_complete_reducibility

-- Lemma 6.21 (p. 93). An irreducible finite-dimensional module has vanishing H¹.
-- The proof of the general case also covers this restriction.
#check firstWhiteheadLemma
-- Lemma 6.22 (p. 93). For every finite-dimensional V, lift 1 in the trivial quotient
-- of the extension defined by a cocycle. The lift yields a vector whose coboundary is that cocycle.
#check firstWhiteheadLemma

-- Remark 6.23 (p. 94). Splitting extensions of the trivial module gives the same proof as
-- Ext¹(ℂ,V) = 0. Statement only for the further results on this page. Hⁱ(g,V) = 0 for i > 0
-- and nontrivial irreducible V. For compact simply connected G, Hⁱ(Lie(G),ℝ) ≅ Hⁱ(G,ℝ).
#check firstWhiteheadLemma
-- Theorem 6.24 (p. 94). A reductive algebra is the internal direct sum of its
-- center and a semisimple ideal. The adjoint image is semisimple by 5.40.
-- Apply 6.20 to its action on the original Lie algebra.
#check semisimple_ad_range
#check exists_semisimple_complement_center

/-! ## 6.4. Semisimple elements and toral subalgebras -/

-- Definition 6.25 (p. 95). Apply semisimplicity or nilpotence to the endomorphism ad(x).
#check Module.End.IsSemisimple
#check IsNilpotent

-- Theorem 6.26 (p. 95). Statement only. Every x has a unique x = s + n with semisimple
-- s, nilpotent n and [s,n] = 0. Every y commuting with x commutes with s. The operator
-- decomposition applied to ad(x) supplies the semisimple and nilpotent parts in End(g).
#check Module.End.exists_isNilpotent_isSemisimple
#check LieDerivation.IsKilling.exists_eq_ad
-- Lemma 6.27 (p. 95). Bracketing generalized eigenvectors adds their eigenvalues.
#check LieModule.lie_mem_maxGenEigenspace_toEnd
-- Corollary 6.28 (p. 95). A nonzero semisimple complex Lie algebra
-- contains a nonzero semisimple element. The nonzero hypothesis excludes the zero algebra.
#check exists_nonzero_ad_semisimple
-- Definition 6.29 (p. 96). Torality combines commutativity and adjoint semisimplicity.
#check IsToral

-- Theorem 6.30 (p. 96). For toral h the ordinary weight spaces agree with the
-- independent generalized ones and span g, with h ⊆ g₀. Brackets add weights.
-- For any invariant B, gα and gβ are orthogonal if α+β ≠ 0. When B is symmetric
-- and nondegenerate, its restriction to gα × g₋α is a perfect pairing.
#check genWeightSpace_eq_weightSpace_of_semisimple
#check toral_iSup_weightSpace
#check mem_zeroWeightSpace_of_mem_abelian
#check LieModule.iSupIndep_genWeightSpace
#check invariantForm_orthogonal_weightSpaces
#check perfectPair_opposite_weightSpaces
#check LieAlgebra.rootSpaceProduct
-- Lemma 6.31 (p. 96). At weight zero the preceding perfect pairing makes B
-- nondegenerate on g₀. Statement only for reductivity of g₀ and its closure
-- under taking the two Jordan components.
#check LinearMap.IsPerfPair.nondegenerate
#check perfectPair_opposite_weightSpaces

/-! ## 6.5. Cartan subalgebra -/

-- Definition 6.32 (p. 97). A Cartan subalgebra here is a toral subalgebra equal to
-- its centralizer. Mathlib's general definition uses nilpotence and self-normalization.
#check LieSubalgebra.IsCartanSubalgebra
-- Remark 6.33 (p. 97). In the semisimple setting the definitions agree. The zero
-- generalized weight subalgebra characterizes Cartan subalgebras among nilpotent candidates.
#check LieAlgebra.zeroRootSubalgebra_eq_iff_is_cartan
#check LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra

-- Example 6.34 (p. 97). The traceless diagonals are Cartan in sl(n,ℂ). The calculation
-- proving self-centralization appears explicitly in Example 6.47 below.
#check centralizes_diagonal_iff
-- Theorem 6.35 (p. 97). Statement only. A toral subalgebra maximal by inclusion is Cartan.
#check LieAlgebra.zeroRootSubalgebra_eq_iff_is_cartan
-- Corollary 6.36 (p. 97). A Cartan subalgebra exists, even as an Engel subalgebra.
#check LieAlgebra.exists_isCartanSubalgebra_engel
-- Equation (6.1) (p. 97). The common Cartan dimension is the rank (see 6.52).
-- Example 6.37 (p. 97). In sl(n,ℂ), n ≥ 1, the traceless diagonal matrices
-- have dimension n−1. Statement only for identifying this dimension with the Lie rank.
#check finrank_tracelessDiagonal
#check centralizes_diagonal_iff

/-! ## 6.6. Root decomposition and root systems -/

-- Theorem 6.38 (pp. 97–98). The adjoint weight decomposition has zero part H and
-- nonzero parts gα. Brackets add weights, and κ pairs opposite spaces nondegenerately.
#check LieAlgebra.cartan_sup_iSup_rootSpace_eq_top
#check LieModule.iSupIndep_genWeightSpace
#check LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace
#check LieAlgebra.rootSpaceProduct
#check LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero
#check LieAlgebra.mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg
#check LieAlgebra.IsKilling.traceForm_cartan_nondegenerate

-- Theorem 6.39 (p. 98). Statement only. For a direct sum of simple ideals the Cartans
-- are precisely the sums of Cartans in the factors. The root sets are their disjoint union.
-- Example 6.40 (pp. 98–99). In sl(n), Eᵢⱼ spans the root space for εᵢ−εⱼ.
-- On traceless diagonals κ(d,d′) = 2n Σᵢ dᵢ d′ᵢ. The dual form has factor 1/(2n)
-- on representatives with coordinate sum zero. The bracket computation is checked here.
#check diagonal_lie_matrixUnit

-- Equation (6.4) (p. 99). The form identifies α with Hα in H.
#check LieAlgebra.IsKilling.cartanEquivDual
-- Lemma 6.41 (p. 99). On opposite root spaces [e,f] = B(e,f) Hα. The declaration
-- specializes this identity to the Killing form.
#check LieAlgebra.IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg
-- Lemma 6.42 (p. 99). α(Hα) ≠ 0. The normalized hα = 2Hα/α(Hα) has α(hα)=2
-- and completes a suitable opposite pair to an sl₂-triple. Such a triple recovers the
-- same coroot, independently of the choice of invariant form.
#check LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero
#check LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero
#check IsSl2Triple.h_eq_coroot
-- Lemma 6.43 (p. 100). The sum of ℂhα and the
-- root spaces for all nonzero integer multiples of α is the adjoint sl₂α-module.
#check LieAlgebra.IsKilling.sl2SubmoduleOfRoot_eq_sup
#check rootSlTwo_adjoint_irreducible

-- Theorem 6.44 (pp. 100–101). Roots span H*, coroots span H, root spaces have dimension
-- one, Cartan integers are integral, reflections permute roots, and only ±α are parallel
-- to α. Statement only for irreducibility of the sl₂α-module ⊕ₖg(β+kα), β ≠ ±α.
-- The nonzero bracket below and dimension one give [gα,gβ] = g(α+β) when α+β is a root.
#check LieAlgebra.IsKilling.span_weight_isNonZero_eq_top
#check LieAlgebra.IsKilling.biSup_corootSpace_eq_top
#check LieAlgebra.IsKilling.finrank_rootSpace_eq_one
#check LieAlgebra.IsKilling.apply_coroot_eq_cast
#check LieAlgebra.IsKilling.reflectRoot
#check LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul
#check LieAlgebra.IsKilling.exists_mem_rootSpace_lie_ne_zero

-- Theorem 6.45 (pp. 101–102). Statement only. The real span Hℝ of coroots is a real
-- form of H, with positive definite κ. The real root span is its dual, the functionals
-- taking real values on Hℝ. The restriction of κ is computed by summing over roots.
#check LieAlgebra.IsKilling.restrict_killingForm_eq_sum
-- Remark 6.46 (p. 102). Statement only. For a compact form compatible with H,
-- its intersection with H is iHℝ. Compatibility is needed: choose H as the
-- complexification of a maximal torus in that compact form. For the standard H in sl(n),
-- su(n) meets H in the purely imaginary traceless diagonals.

/-! ## 6.7. Regular elements and conjugacy of Cartan subalgebras -/

-- Example 6.47 (p. 102). In an eigenbasis of a matrix with distinct eigenvalues,
-- its centralizer is diagonal. Intersect with sl(n) to get the traceless diagonals.
#check centralizes_diagonal_iff
-- Definition 6.48 (p. 102). Nullity is the dimension of the generalized zero space of
-- ad(x), equivalently the order of zero in its characteristic polynomial.
#check LieAlgebra.finrank_engel
-- Definition 6.49 (p. 102). The minimum nullity gives the rank. A regular element
-- attains it. This convention counts algebraic multiplicity at zero.
#check LieAlgebra.isRegular_iff_finrank_engel_eq_rank
#check LieAlgebra.exists_isRegular

-- Example 6.50 (p. 102). Statement only. In gl(n) the eigenvalue differences λᵢ−λⱼ
-- of ad(x) give nullity Σ mλ² for algebraic multiplicities mλ. Rank is n for gl(n)
-- and n−1 for sl(n), n ≥ 1. In both cases regularity means distinct eigenvalues.
#check diagonal_lie_matrixUnit
-- Lemma 6.51 (pp. 102–103). The regular set is path connected,
-- open and dense. It is the nonvanishing locus of one characteristic-polynomial coefficient.
#check LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero
#check regularLocus_topology
-- Proposition 6.52 (p. 103). Statement only. dim H = rank(g). The regular elements
-- of H are its open dense complement of the hyperplanes ker α for all roots α.
#check LieAlgebra.isRegular_iff_finrank_engel_eq_rank
-- Every prescribed Cartan has a point outside all root hyperplanes.
#check exists_cartan_avoiding_roots
-- Theorem 6.53 (pp. 103–104). The centralizer of a regular semisimple x is Cartan.
-- Every Cartan occurs as the centralizer of a root-avoiding semisimple point.
-- Statement only for global regularity of this point (equality of its Engel dimension to rank).
#check cartan_centralizer_of_avoiding_roots
#check regular_engel_isCartan
#check regular_mem_engel_iff
-- Corollary 6.54 (p. 104). With Definition 6.49 every regular x is
-- semisimple and belongs to precisely one Cartan.
#check regular_ad_semisimple
#check regular_existsUnique_cartan
-- Theorem 6.55 (p. 104). Statement only. For a connected group integrating g, its
-- adjoint action carries any given Cartan subalgebra to any other.

end Chapter06

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
