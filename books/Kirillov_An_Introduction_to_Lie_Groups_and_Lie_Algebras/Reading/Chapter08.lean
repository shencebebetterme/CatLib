/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:45:52 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Factorization
public import CatLib.LieTheory.CompleteReducibility
public import CatLib.LieTheory.HighestWeight.AdjointSlThree
public import CatLib.LieTheory.HighestWeight.CasimirShift
public import CatLib.LieTheory.HighestWeight.HighestGenerator
public import CatLib.LieTheory.HighestWeight.CyclicWeightLine
public import CatLib.LieTheory.HighestWeight.FiniteIntegrable
import CatLib.LieTheory.HighestWeight.WeightReflection
public import CatLib.LieTheory.HighestWeight.IntegralSlTwoWeights
public import CatLib.LieTheory.HighestWeight.OrdinaryWeightQuotients
public import CatLib.LieTheory.HighestWeight.SlTwoStrings
public import CatLib.LieTheory.HighestWeight.WeightBasisCharacters
public import CatLib.LieTheory.RootSystem.DominantOrbit
import CatLib.LieTheory.RootSystem.Denominator
import CatLib.LieTheory.RootSystem.Opposition
import CatLib.LieTheory.HighestWeight.ClebschGordan
import CatLib.Modular.WZW.AllTypes
import CatLib.Modular.WZW.TypeAOrbit
import CatLib.Modular.WZW.WeightCharacter
public import CatLib.LieTheory.RootSystem.ChamberGalleries
import CatLib.Modular.WeylDimensionProduct
public import CatLib.LieTheory.HighestWeight.TypeAExamples
public import CatLib.LieTheory.HighestWeight.IntegrablePart
public import CatLib.LieTheory.RootSystem.ChamberOrbit
public import CatLib.LieTheory.HighestWeight.WeightCalculations

public import CatLib.LieTheory.HighestWeight.VermaModule
public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import CatLib.LieTheory.HighestWeight.BGG
public import CatLib.LieTheory.HighestWeight.Casimir
public import CatLib.LieTheory.HighestWeight.CharacterOperations
public import CatLib.LieTheory.EnvelopingAlgebra.Casimir
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Tactic.Ring

/-! # Chapter 8. Representations of Semisimple Lie Algebras

Throughout, 𝔤 is finite-dimensional, complex and semisimple. Fix a Cartan subalgebra 𝔥,
positive roots R⁺, simple roots αᵢ, Weyl group W and weight lattice P. Write Q₊ for the
nonnegative integral span of the simple roots and ρ for half the sum of the positive roots.
M(λ) and L(λ) denote the Verma module and its simple quotient. -/

namespace books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras

open CatLib.LieTheory

section Chapter08

/-! ### §8.1. Weight decomposition and characters -/

-- Definition 8.1 (p. 131). A vector of weight λ is a simultaneous eigenvector for 𝔥,
-- allowing the zero vector. λ occurs as a weight precisely when this space is nonzero.
#check LieModule.mem_weightSpace

-- p. 131. Distinct ordinary weight spaces are independent, and in finite dimension only
-- finitely many occur. They lie in the corresponding independent generalized weight spaces.
#check LieModule.weightSpace_le_genWeightSpace
#check LieModule.iSupIndep_genWeightSpace
#check LieModule.finite_genWeightSpace_ne_bot

-- Theorem 8.2 (p. 132). Restriction to each root sl₂ diagonalizes its coroot operator
-- with integral eigenvalues. Since the coroots span 𝔥, every generalized weight space is
-- an ordinary weight space. These independent spaces span the original module.
#check slTwo_integral_eigenspaces_span_of_triple
#check ordinaryWeight_coroot_integral
#check iSup_ordinaryCartanWeights_eq_top
#check ordinaryWeightSpaces_independent

-- Lemma 8.3 (p. 132). A root vector of weight α carries V[λ] into V[λ + α].
#check lie_mem_weightSpace_add

-- Equations (8.4–5), p. 132. Multiplication in ℂ[P] adds exponents. On the torus
-- 𝔥/(2πiQ∨), e^λ evaluates at t as exp(λ(t)).
#check AddMonoidAlgebra.single_mul_single

-- Definition 8.4 (p. 132). The coefficient of e^λ is dim V[λ]. The integral coefficients
-- embed canonically into the book’s complex group algebra.
#check formalCharacter_coeff

-- Remark 8.5 (p. 132). Statement only. On exponentiating t ∈ 𝔥 to the simply connected
-- group, evaluation of the formal character at t equals the trace of exp(t) on V.

-- Example 8.6 (p. 133). In sl₂ the weights of Vₙ are n, n−2, …, −n, each once.
-- Multiplication by x−x⁻¹ telescopes its Laurent polynomial to x^(n+1)−x^(-n−1).
#check slTwo_character_identity

-- Lemma 8.7 (p. 133). The trivial line has character 1. In a finite direct sum,
-- each weight space splits into the corresponding summands, so their characters add.
#check formalCharacter_trivial
#check formalCharacter_directSum
-- Collecting homogeneous bases proves both tensor multiplicativity and weight negation under duality.
#check formalCharacter_tensor
#check formalCharacter_dual

-- Theorem 8.8 (p. 133). For every w ∈ W and weight λ of a finite-
-- dimensional module, dim V[wλ] = dim V[λ]. Thus W fixes the formal character.
-- The root-string injections preserve all Cartan eigenvalue conditions
-- after reflection. Apply the inverse reflection and induct on a Weyl word.
#check slTwo_stringBasis
#check weyl_weight_multiplicity

/-! ### §8.2. Highest weight representations and Verma modules -/

-- Definition 8.9 (p. 134). A highest weight generator has weight λ and is killed by 𝔫⁺.
#check IsHighestWeightGenerator

-- Theorem 8.10 (p. 134). A weight maximizing the chamber grading supplies an ordinary
-- eigenvector killed by every positive root space. Irreducibility makes it cyclic.
#check exists_highestWeightGenerator

-- Equations (8.6–9), p. 134. The class of 1 generates M(λ) with the given Cartan
-- eigenvalues and positive-root annihilators. Monomials multiply the relations on the left.
#check VermaModule
#check vermaRelations
#check vermaLift_unique

-- Remark 8.11 (p. 134). Statement only. The same module is induced from the one-dimensional
-- 𝔟 = 𝔥 ⊕ 𝔫⁺ module ℂλ, i.e. M(λ) ≅ U(𝔤) ⊗_{U(𝔟)} ℂλ.

-- Example 8.12 (p. 135). In sl₂, identify 𝔥* with ℂ by evaluation at h, so α(h) = 2.
-- The strings fⁿv in the Verma module have h-eigenvalues λ − 2n (Lemma 4.58).
#check IsSl2Triple.HasPrimitiveVectorWith.lie_h_pow_toEnd_f

-- Lemma 8.13 (p. 135). The canonical U(𝔤)-linear map M(λ) → V is surjective when the
-- highest vector generates V. The first isomorphism theorem gives the quotient by its kernel.
#check vermaQuotientEquiv

-- Theorem 8.14 (p. 135). Statement only. u ↦ u vλ identifies U(𝔫⁻) with M(λ).
-- The weights are exactly λ−Q₊. Their spaces are finite-dimensional and dim M(λ)[λ] = 1.
#check envelopingFactorization

-- Theorem 8.15 (pp. 135–136). Statement only. For any highest weight module V of weight
-- λ, U(𝔫⁻) → V is onto, V is a direct sum of finite-dimensional V[μ] with λ−μ ∈ Q₊,
-- and dim V[λ] = 1. Parts (1) and (3) print Mλ where the proof uses V.
#check vermaLift_surjective
#check quotient_ordinaryWeightSpace_eq_map

-- Lemma 8.16 (p. 136). If an abelian finite-dimensional 𝔥 acts with
-- an ordinary weight decomposition into finite-dimensional spaces, submodules and
-- quotients inherit that decomposition, even when the original module is infinite-dimensional.
#check ordinaryWeightSpaces_independent
#check submodule_iSup_ordinaryWeights
#check quotient_ordinaryWeightSpace_eq_map
#check quotient_ordinaryWeights_span
#check quotient_ordinaryWeightSpace_finite

-- Corollary 8.17 (p. 136). Statement only. The highest weight is unique in a highest
-- weight module, and any two highest weight generators are proportional.

/-! ### §8.3. Classification of irreducible finite-dimensional representations -/

-- Theorem 8.18 (p. 137). Statement only. For every λ ∈ 𝔥*, M(λ) has a unique maximal
-- proper submodule. Its quotient L(λ) is the unique simple highest weight module of weight λ.
-- Once 8.14 establishes the top line and weight decomposition, the maximal submodule is unique.
#check unique_maximal_of_cyclic_weightLine
#check vermaQuotientEquiv

-- Example 8.19 (p. 137). Statement only. For sl₂, L(λ) has dimension λ+1 if λ ∈ ℕ.
-- For every other complex λ, M(λ) is already simple.
#check slTwo_string_finrank
#check IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_ne_zero_of_eq_nat
#check IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_eq_zero_of_eq_nat

-- Corollary 8.20 (p. 137). Statement only. Every finite-dimensional irreducible is L(λ)
-- for some λ. Maximizing the chamber grading gives the generator for the Verma quotient.
#check exists_highestWeightGenerator
#check vermaQuotientEquiv
#check unique_maximal_of_cyclic_weightLine

-- Definition 8.21 (p. 137). A dominant integral weight takes nonnegative integer
-- values on the positive coroots, equivalently on every simple coroot.
#check IsDominantIntegralWeight
#check weylVector_isDominantIntegral

-- Lemma 8.22 (pp. 137–138). P₊ is P intersected with the closed
-- dominant chamber. Every W-orbit in P contains exactly one member of P₊.
#check weyl_mem_integralWeights
#check exists_dominantIntegral_in_orbit
#check dominant_iff_integral_nonneg
#check unique_dominantIntegral

-- Theorem 8.23 (p. 138). Statement only. L(λ) is finite-dimensional iff λ ∈ P₊.
#check IsSl2Triple.HasPrimitiveVectorWith.exists_nat
-- Corollary 8.24 (p. 138). Statement only. λ ↦ L(λ) bijects P₊ with the isomorphism
-- classes of irreducible finite-dimensional 𝔤-modules.
#check exists_highestWeightGenerator

-- Theorem 8.25 (p. 138). Statement only. Write nᵢ = λ(hᵢ) for λ ∈ P₊ and let Mᵢ be
-- generated inside M(λ) by fᵢ^(nᵢ+1)vλ. Then M(λ)/(∑ Mᵢ) is finite-dimensional.
#check slTwo_reflectedPrimitive
#check integrable_of_cyclic_strings

-- Example 8.26 (p. 139). For simple 𝔤 the adjoint weights are its roots (multiplicity 1)
-- and 0 (multiplicity rank 𝔤). Its highest root θ in slₙ is e₁−eₙ.
-- Mathlib proves the nonzero multiplicity assertion.
#check LieAlgebra.IsKilling.finrank_rootSpace_eq_one

/-! ### §8.4. Bernstein–Gelfand–Gelfand resolution -/

-- Lemma 8.27 (p. 139). For a singular weight vector of weight μ in M(λ), the
-- universal property constructs the map M(μ) → M(λ) sending its generator to that vector.
#check vermaLift
-- Statement only. If the vector is nonzero, the map is injective.
#check vermaLift_ne_zero
-- Theorem 8.28 (pp. 139–140). Statement only. For dominant integral λ each Mᵢ from
-- Theorem 8.25 is M(sᵢ·λ), and their sum is the kernel of M(λ) → L(λ).
#check slTwo_reflectedPrimitive

-- Example 8.29 (p. 140). Statement only. In sl₂ one gets L(n) ≅ M(n)/M(−n−2).
-- The printed −n−1 is a slip. Applying f exactly n+1 times lowers n to −n−2.
#check slTwo_reflectedPrimitive
example (n : ℤ) : n - 2 * (n + 1) = -n - 2 := by ring

-- Equation (8.20), p. 140. Conjugating the Weyl action by translation by ρ gives the dot action.
#check shiftedWeight_mul

-- Theorem 8.30 (p. 140). Statement only. For λ ∈ P₊, L(λ) admits an exact augmented
-- resolution with kth term ⨁_{ℓ(w)=k} M(w·λ), from M(w₀·λ) down to M(λ) → L(λ) → 0.
#check BGGTerm
#check HasBGGResolution

-- Example 8.31 (p. 140). Statement only. For sl₂ it is 0 → M(−n−2) → M(n) → L(n) → 0.
#check slTwo_reflectedPrimitive
-- Example 8.32 (p. 141). Statement only. For sl₃ the successive Weyl indices, from
-- degree 3 down to degree 0, are {s₁s₂s₁}, {s₁s₂,s₂s₁}, {s₁,s₂}, {1}.
-- The inclusions between these Verma modules give Bruhat order (up to the order convention),
-- which also describes incidence of Schubert cell closures in G/B.

/-! ### §8.5. Weyl character formula -/

-- (8.21), p. 141. The completed weight algebra allows sums whose support lies in a
-- finite union of translates of −Q₊. This includes characters of integral Verma modules.
-- Lemma 8.33 (pp. 141–142). Statement only. In this completion,
-- ch M(λ) = e^λ ∏_{α∈R⁺}(1−e^(−α))⁻¹. The coefficient at λ−β is the number of
-- tuples (nα) of nonnegative integers with ∑ nα α = β (Kostant's partition function).
#check filteredPBW

-- Theorem 8.34 (p. 142). Statement only. For λ ∈ P₊, ch L(λ) times the Weyl
-- denominator equals ∑_{w∈W} (−1)^ℓ(w) e^(w(λ+ρ)). Both sides lie in the group algebra.
#check HasWeylCharacter
#check slTwo_character_identity
-- Over the full weight lattice the rank-one string satisfies the
-- denominator-cleared identity before any specialization.
#check RankOne.numerator
-- CatLib proves the quantum-group version for every listed Dynkin
-- family at all alcove points. The classical module case remains.
#check CatLib.WZW.DynkinType.characters

-- Remark 8.35 (p. 142). Kirillov derives the formula by taking the alternating
-- character of the BGG resolution, and mentions proofs independent of that resolution.

-- Corollary 8.36 (p. 143). Aρ = e^ρ ∏_{α>0}(1−e^(−α)), the
-- Weyl denominator identity, is Theorem 8.34 evaluated on the trivial representation.
#check weylDenominator
#check typeA_denominator
#check WeylDenominator.identity

section
open RootPairing WeylWord WeylDenominator
open scoped Classical
variable {ι M N : Type*} [Fintype ι] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] [Fintype P.weylGroup] (b : P.Base)

-- Testing the Weyl denominator against a point mass gives exactly the
-- coefficient of each monomial. The determinant on a shortest word has
-- sign (−1)^ℓ by the inversion-count theorem in Chapter 7.
theorem integralWeylDenominator :
    weylAlternant (weylInversionCount P b) (weylVector P b) =
      weylDenominator ((positives b).map P.root) (weylVector P b) := by
  let ε : P.weylGroup →* ℂ := (Affine.sign P.flip).comp (Affine.linearPart P.flip)
  have hs (j) (h : j ∈ b.support) : ε (weylGroup.ofIdx P j) = -1 := by
    simpa only [eval_cons, eval_nil, mul_one, List.length_singleton, pow_one] using!
      Affine.sign_word P.flip b.flip [⟨j,h⟩]
  have es (w : P.weylGroup) : ε w = (-1) ^ weylInversionCount P b w := by
    obtain ⟨l,hw,hl⟩ := shortest b w
    rw [← hl, ← hw]
    exact Affine.sign_word P.flip b.flip l
  have term (s : Finset ι) :
      AddMonoidAlgebra.single (weylVector P b) (1 : ℤ) *
        ((-1)^s.card * ∏ i ∈ s, AddMonoidAlgebra.single (-P.root i) 1) =
        AddMonoidAlgebra.single (exponent b s) ((-1) ^ s.card) := by
    rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, Finset.sum_neg_distrib]
    rw [show (-1 : AddMonoidAlgebra ℤ M) ^ s.card =
      AddMonoidAlgebra.single 0 ((-1 : ℤ) ^ s.card) by
        simpa using! AddMonoidAlgebra.single_pow (0 : M) (-1 : ℤ) s.card]
    simp [AddMonoidAlgebra.single_mul_single, exponent, sub_eq_add_neg]
  rw [weylAlternant, weylDenominator, Finset.prod_map, Finset.prod_sub, Finset.mul_sum]
  simp only [Finset.prod_const_one, mul_one, term]
  ext x
  have h := WeylDenominator.identity b ε hs (fun y => if y = x then 1 else 0)
  simp only [expansion, es, mul_ite, mul_one, mul_zero] at h
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact_mod_cast h
end

-- Corollary 8.37 (p. 143). Statement only. ch L(λ) = A(λ+ρ)/Aρ and w(Aρ) = (−1)^ℓ(w) Aρ.
#check weylAlternant_skew
#check WeylDenominator.coeff_smul

-- Definition 8.38 (p. 143). For an integral normalization of the form, push each
-- monomial e^μ to q^(2(ρ,μ)). Evaluating this quantum dimension at q=1 sums multiplicities.
#check AddMonoidAlgebra.mapDomainRingHom

-- Theorem 8.39 (pp. 143–144). Statement only. With [a] = q^a−q^(−a), the quantum
-- dimension of L(λ) is ∏_{α>0} [(λ+ρ,α)]/[(ρ,α)]. In the displayed formula the second
-- exponent in each difference lacks its minus sign. The proof uses opposite exponents.
-- The following derives the product by swapping the two arguments of
-- the Weyl sum. The character and denominator identities are inputs here.
#check CatLib.alternant_swap
#check CatLib.quantumDimension_of_weyl
-- The denominator evaluation holds for every real functional and
-- complex parameter. At a WZW root of unity the cleared formal character
-- gives the pivotal dimension of any module with that weight sum.
#check WeylDenominator.exponential
#check CatLib.WZW.DynkinType.character_of_weights
#check CatLib.WZW.DynkinType.pivotalDim_eq_qdim
-- For alcove simples the sine product holds at every nonnegative level.
#check CatLib.WZW.DynkinType.quantum_dimension

-- Corollary 8.40 (p. 144). Statement only. For λ ∈ P₊, dim L(λ) is the product over
-- positive roots of ⟨λ+ρ,α∨⟩/⟨ρ,α∨⟩. The opening quantifier prints α for λ.
#check weylDimensionProduct
#check slTwo_string_finrank

/-! ### §8.6. Multiplicities -/

-- Theorem 8.41 (pp. 144–145). Statement only. The characters ch L(λ), λ ∈ P₊, are
-- a vector-space basis of ℂ[P]^W. Given ch V, the coefficient at any maximal occurring
-- weight λ gives the multiplicity of L(λ). Subtract that many copies of ch L(λ) and repeat.
#check weyl_complete_reducibility
-- In rank one the invariant Laurent polynomials have a unique integral
-- expansion in strings. Successive coefficient differences recover the
-- multiplicities without a choice of subtraction order.
#check RankOne.character_ring
#check RankOne.expansion_coeff
#check RankOne.clebsch_gordan

/-! ### §8.7. Representations of sl(n, ℂ) -/

-- p. 145. Weights are tuples modulo adding a common coordinate. Setting the last entry
-- to zero identifies dominant weights with partitions with at most n−1 nonzero rows.
#check YoungDiagram.rowLens

-- Example 8.42 (p. 146). The defining module has weights eᵢ and
-- highest weight e₁, drawn as a single box.
#check diagonal_weight_iff_coordinate
#check strictlyUpper_mulVec_first
#check specialLinear_standard_irreducible
-- Example 8.43 (p. 146). Statement only. Symᵏ ℂⁿ has highest weight k e₁, a row of k boxes.
-- Example 8.44 (p. 146). Statement only. For 1 ≤ k < n, ∧ᵏ ℂⁿ has highest weight
-- e₁+⋯+eₖ, a column of k boxes. The top exterior power is trivial on slₙ.
-- More generally L(λ) occurs in the tensor power of degree ∑ λᵢ with Young symmetry λ.
-- The initial k-subset has the fundamental degree, is dominant, and
-- its Weyl orbit consists of all k-subsets.
#check CatLib.WZW.TypeA.initial_degree
#check CatLib.WZW.TypeA.dominant_initial
#check CatLib.WZW.TypeA.exteriorEquiv

-- Example 8.45 (p. 146). For the adjoint of sl₃, e₁−e₃ has dominant
-- representative (2,1,0). Indeed e₁+e₂+e₃ vanishes on trace-zero diagonal matrices.
#check diagonal_lie_matrixUnit
#check strictlyUpper_lie_highestRoot
#check slThree_highestRoot_cyclic
example (h₁ h₂ h₃ : ℤ) (h : h₁ + h₂ + h₃ = 0) : h₁ - h₃ = 2 * h₁ + h₂ := by
  linear_combination -h

-- (8.25), p. 146. The torus coordinates satisfy ∏ xᵢ = 1.
-- Theorem 8.46 (pp. 146–147). The Vandermonde determinant with descending powers
-- is ∏_{i<j}(xᵢ−xⱼ). In (8.26) the second exponent is n−2, as in the proof.
#check typeA_denominator

-- Theorem 8.47 (p. 147). Statement only. For λ₁ ≥ ⋯ ≥ λₙ ≥ 0, ch L(λ) is the Schur
-- polynomial det(xᵢ^(λⱼ+n−j)) / det(xᵢ^(n−j)), using 1-based indices.
-- Expand the numerator in the column order of the Vandermonde formula.
theorem typeA_numerator {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (μ : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => x i ^ (μ j + j.rev.val)).det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, x (σ i) ^ (μ i + i.rev.val) :=
  Matrix.det_apply _

-- Example 8.48 (p. 147). In type A₂ the fundamental alternant quotient is x+y+z.
-- This identity also makes sense when two torus coordinates coincide.
example {R : Type*} [CommRing R] (x y z : R) :
    x^3*y - x^3*z - y^3*x + y^3*z + z^3*x - z^3*y =
      (x+y+z) * (x-y) * (x-z) * (y-z) := by ring

/-! ### §8.8. Harish-Chandra isomorphism -/

-- Proposition 8.49 (p. 148). Statement only. PBW symmetrization restricts to a filtered
-- linear isomorphism from the invariant symmetric tensors S(𝔤)^G onto the center of U(𝔤).
#check quadraticSymmetrization_eq_product
#check casimirOfBasis_mem_center
-- Theorem 8.50 (p. 148). Statement only. Restricting polynomials to the Cartan gives an
-- algebra isomorphism S(𝔤)^G ≃ S(𝔥)^W, using the invariant form to identify the duals.
-- Example 8.51 (p. 149). For a symmetric invariant tensor ∑ aᵢ⊗bᵢ, averaging
-- the two orders gives ∑ aᵢ bᵢ in U(𝔤). With a basis and its dual under an
-- invariant nondegenerate symmetric form this is the central Casimir element of §6.3.
#check quadraticSymmetrization_eq_product
#check envelopingProduct_tmul
#check casimirOfBasis_mem_center

-- Theorem 8.52 (pp. 149–150). Statement only. Each central z acts on every highest
-- weight module of weight λ by χz(λ+ρ), for a unique polynomial χz in S(𝔥).
-- The assignment is an algebra homomorphism into the W-invariants.
#check slTwo_casimir_act_highest
#check casimirOfBasis_act_shiftedNorm

-- Example 8.53 (p. 150). In a basis of Cartan vectors and normalized pairs of
-- opposite root vectors the Casimir acts on the highest vector by the sum of
-- the Cartan products and positive-root brackets. In rank one this gives λ(λ+2)/2.
-- The invariant form identifies each opposite-root bracket with the corresponding root.
-- Contracting with the dual Cartan basis gives (λ,λ+2ρ) in every rank.
-- Completing the square gives χC(μ) = (μ,μ)−(ρ,ρ).
#check invariantForm_pair_opposite
#check casimirOfBasis_act_shiftedNorm
#check casimirOfBasis_act_highest
#check slTwo_casimir_act_highest
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (μ ρ : V) :
    B (μ + ρ) (μ + ρ) - B ρ ρ = B μ (μ + (2 : K) • ρ) := by
  simp only [map_add, LinearMap.add_apply, map_smul, smul_eq_mul]
  rw [hB.eq ρ μ]
  ring

-- Theorem 8.54 (p. 150). Statement only. z ↦ χz is an algebra isomorphism
-- Z(U𝔤) ≃ (S𝔥)^W. For homogeneous invariant p of degree n, χ(sym p) and res(p)
-- have the same degree-n term.
-- Corollary 8.55 (p. 151). Statement only. χz(λ) = χz(μ) for every central z
-- precisely when λ and μ are in the same W-orbit.
#check slTwo_casimirScalar_eq_iff
-- p. 151. Statement only. The Duflo isomorphism identifies invariant symmetric tensors
-- with the enveloping center; here it is χ⁻¹ ∘ res. (S𝔥)^W is freely generated in
-- degrees dᵢ+1, where dᵢ are the exponents. For slₙ they are 1,…,n−1. For a connected
-- compact semisimple group, real cohomology is exterior on classes of degrees 2dᵢ+1.

/-! ### §8.9. Proof of Theorem 8.25 -/

-- Definition 8.56 (p. 151). Each simple-root sl₂ subalgebra acts locally finitely.
#check IsIntegrableFor

-- Lemma 8.57 (p. 152). The vectors generating finite-dimensional
-- modules for every simple-root sl₂ form an integrable 𝔤-submodule of any representation.
-- For any finite-dimensional sl₂-stable space N, the action maps 𝔤⊗N
-- to a finite-dimensional sl₂-stable space containing all brackets with N.
#check integrablePart
#check mem_integrablePart
#check isIntegrableFor_integrablePart
-- Lemma 8.58 (p. 152). Every integrable highest weight module
-- is finite-dimensional. In Theorem 8.25 the highest vector in the quotient generates
-- a finite string for each simple root, hence the entire quotient is integrable.
#check integrable_of_cyclic_strings
-- In each finite cyclic sl₂-space the powers of a raising or lowering
-- operator have distinct adjoint weights until they vanish. Apply BK 7.3.7
-- to these Lie generators. This proof only needs cyclicity and integrability.
#check nilpotent_weight_operator
#check finiteDimensional_of_integrable

end Chapter08

end books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras
