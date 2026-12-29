/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:46:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import CatLib.LieTheory.KZCurvature
public import CatLib.HopfAlgebra.Quantum.HighestTensorWeight
public import CatLib.Models.SlTwo.GenericParameter
import CatLib.Models.SlTwo.GenericClebschGordan
public import CatLib.CategoryTheory.CoherentFamily
public import CatLib.RepresentationTheory.DoubleCharacters
public import CatLib.ConformalBlocks.KnizhnikZamolodchikov
import CatLib.HopfAlgebra.Quantum.RootFactorFormal
import CatLib.HopfAlgebra.Quantum.IntegralRepresentation
import CatLib.HopfAlgebra.Quantum.TypeOne
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Normed.Algebra.Exponential
import CatLib.HopfAlgebra.ModuleRep.Braided
import CatLib.Models.SlTwo.WeylString
import CatLib.CategoryTheory.Abelian.Deligne
import CatLib.CategoryTheory.Monoidal.BraidedStrictification
import CatLib.LieTheory.EnvelopingAlgebra.SplitCasimir
import CatLib.LieTheory.HighestWeight.Casimir
import CatLib.LieTheory.HighestWeight.CasimirShift
import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
import CatLib.Models.FiniteVectorSpaces
import CatLib.HopfAlgebra.Quantum.QuantumGroup
import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
import Mathlib.Algebra.Free
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.RepresentationTheory.Rep.Basic

/-! # Chapter 1. Braided Tensor Categories -/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CatLib.ConformalBlocks CatLib.RepresentationTheory
open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib
section Chapter01

/-! ## 1.1. Monoidal tensor categories -/

-- Definition 1.1.1 · p. 9. Over a field k, the homs are k-vector spaces with bilinear
-- composition, and finite biproducts exist (the empty biproduct is zero). In an abelian
-- category every arrow factors through its image and coimage, which agree.
#check CategoryTheory.Linear
#check HasFiniteBiproducts
#check Abelian.coimageImageComparison

-- Example 1.1.2 · p. 9. All and finite-dimensional vector spaces, modules over a
-- k-algebra A, and group representations are abelian.
section
variable (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] (G : Type) [Group G]
#synth Abelian (ModuleCat k)
#synth Abelian (FGModuleCat k)
#synth Abelian (ModuleCat A)
#synth Abelian (Rep k G)
end

-- Definition 1.1.3 and (1.1.1–2) · pp. 9–10. Mathlib excludes the zero object
-- from its simple objects. Semisimplicity here means finite direct sums of simples.
-- Distinct simples have no nonzero maps. The book also assumes End(Vᵢ) = k.
-- Schur's scalar conclusion uses finite-dimensional endomorphism spaces over algebraically closed k.
#check Simple
#check IsFiniteSemisimple
#check isIso_of_hom_simple
#check endomorphism_simple_eq_smul_id

-- Theorem 1.1.4 · pp. 10–11. Quotienting binary bracketings by elementary
-- reassociation gives precisely nonempty words. This works for any multiplication.
#check FreeMagmaAssocQuotientEquiv

-- (1.1.5) · p. 11. A natural map has one component per object. BK's g ∘ f is f ≫ g.
#check NatTrans.naturality

-- Example 1.1.6 · p. 11. Evaluation identifies a finite-dimensional space with its
-- bidual naturally. Passage to the single dual reverses arrows. A central group element
-- gives a natural automorphism of each representation by its action.
#check Module.evalEquiv
#check centralActionIso

-- Definition 1.1.7 · p. 12. The tensor bifunctor has an associator and left and right
-- unitors. BK requires all parallel composites of these constraints to agree. In the
-- additive setting tensor is bilinear, the unit simple, and its endomorphisms scalars.
#check MonoidalCategory
#check MonoidalLinear
#check TensorCategory.unitEndEquiv

-- Examples 1.1.8 · p. 12. The usual tensor of spaces extends to Lie algebra modules
-- (diagonal action), and to modules over a bialgebra (action through Δ, unit through ε).
#synth MonoidalCategory (ModuleCat ℚ)
#synth MonoidalCategory (FGModuleCat ℚ)
#check Bialgebra

-- Theorem 1.1.9 · p. 13. The pentagon and triangle suffice for Mac Lane coherence:
-- any parallel structural morphisms in the free monoidal category are equal.
#check FreeMonoidalCategory.subsingleton_hom

-- Remark 1.1.10 · p. 13. Equivalently, the bracketing graph with pentagons and
-- naturality squares attached is simply connected. With units the graph is infinite.
-- The associahedron gives the unit-free geometric model.

-- Definition 1.1.11 · p. 14. The book calls coherently isomorphic families the
-- universal cover of C. Take a nonempty index set as required in Lemma 1.1.12.
#check CoherentFamily
#check CoherentFamily.componentsEquiv

-- Lemma 1.1.12 · p. 14. Base-component evaluation is fully faithful. Every object is
-- represented by its singleton family.
#check CoherentFamily.coverEquivalence

-- Definition 1.1.13 · p. 14. Strictness means associativity and both unit laws
-- hold on objects by equality, with all three constraint isomorphisms identities.
-- The category of endofunctors with composition realizes this definition.
#check endofunctorMonoidalCategory

-- Theorem 1.1.14 · p. 14. Words in the objects of C form a strict monoidal
-- category. Evaluation of words gives a monoidal equivalence with C.
#check Strictification.wordStrict
#check Strictification.strictMonoidalEquivalence
#check Strictification.strictMonoidalEquivalence_isMonoidal

-- Definition 1.1.15 · p. 15. C₁ ⊠ C₂ consists of finite sums of pairs. Matrix entries
-- of its morphisms are in Hom(X,X′) ⊗ₖ Hom(Y,Y′). Additive functors out correspond to
-- bilinear functors on C₁ × C₂. The empty product is Vec_f(k). EGNO's analogous
-- universal property below additionally requires abelian categories and right exactness.
#check DeligneTensorProduct.equivalence

/-! ## 1.2. Braided tensor categories -/

-- Definition 1.2.1 · pp. 15–16. The group Bₙ consists of isotopy classes of n
-- monotone strands between fixed sets of endpoints. Multiplication stacks braids.

-- Theorem 1.2.2 (Artin) · p. 16. Statement only for the topological presentation.
-- Adjacent crossings bᵢ generate Bₙ, with bᵢbⱼ = bⱼbᵢ for |i−j| > 1 and
-- bᵢbᵢ₊₁bᵢ = bᵢ₊₁bᵢbᵢ₊₁. The latter identity in a braided category is checked.
-- The presented group acts on tensor powers and maps onto the endpoint permutation group.
#check ArtinBraid.GroupOn
#check ArtinBraid.crossing_distant
#check ArtinBraid.crossing_braid
#check ArtinBraid.endpointPerm_surjective
#check ArtinBraid.action_generator

-- Definition 1.2.3 · pp. 16–17. A natural crossing of ordered tensor factors
-- determines structural isomorphisms depending only on the represented braid.
#check BraidedCategory.braiding
#check BraidedCategory.braiding_naturality

-- Remark 1.2.4 · p. 17. A braiding is additional structure on a monoidal category.
#check BraidedCategory

-- Theorem 1.2.5 (Joyal–Street) · pp. 17–18. Statement only for the equivalence with
-- isotopy of braids. The pentagon, triangle and these two hexagons are the local axioms.
#check BraidedCategory.hexagon_forward
#check BraidedCategory.hexagon_reverse
-- Evaluation also transports the braiding to the strict category of words.
#check Strictification.evaluation_braiding
-- All words representing the same algebraic braid act identically on the tensor power.
#check ArtinBraid.action

-- Definition 1.2.7 · p. 18. A second crossing in the opposite order cancels the first.
#check SymmetricCategory.symmetry

-- Examples 1.2.8 · p. 18. The ordinary swap is symmetric for vector spaces and for
-- modules over a cocommutative bialgebra. For a quasitriangular bialgebra use P ∘ R;
-- For a Hopf algebra with bijective antipode EGNO supplies the three equations (1.2.8–10) on the universal R-matrix.
#synth SymmetricCategory (ModuleCat ℚ)
#check QuasitriangularStructure
#check QuasitriangularStructure.ofCocommutative

-- Definition 1.2.10 · pp. 18–19. A strong monoidal functor preserves braiding.
-- BK's J maps F(X ⊗ Y) to FX ⊗ FY, the inverse of the usual tensorator.
#check Functor.Braided
#check Functor.OplaxMonoidal.δ

/-! ## 1.3. Quantum groups -/

-- Definition 1.3.1 · pp. 19–20. The Drinfeld–Jimbo algebra is generated by
-- eᵢ, fᵢ, and group-likes qʰ for h in the coroot lattice, with torus, commutator and
-- quantum Serre relations. Here a short root has squared length 2 and qᵢ = q^dᵢ.
-- CatLib uses the symmetrizers dᵢ and a parameter with qᵢ ≠ qᵢ⁻¹.
#check QuantumGroup.Datum
#check QuantumGroup.U
#check QuantumGroup.relations
#check QuantumSL2
#check QuantumSL2Generator.Relation
#check quantumInteger

-- (1.3.7–15) · p. 20. Δ(eᵢ)=eᵢ⊗Kᵢ+1⊗eᵢ, Δ(fᵢ)=fᵢ⊗1+Kᵢ⁻¹⊗fᵢ.
#check QuantumGroup.delta
#check QuantumGroup.comul_gen
#check QuantumGroup.hasBijectiveAntipode
#check QuantumGroup.unique
-- Statement only for the representation theory. On weight modules the completed R-matrix gives
-- P ∘ R as braiding; for formal q the simple labels and fusion multiplicities are classical.
-- For an ordinary universal R-matrix EGNO constructs the crossing and its braided axioms.
#check ModuleRep.braidingIso
#check ModuleRep.braidedCategory
-- The coproduct adds total weights and annihilates tensors of highest vectors by Eᵢ.
-- Any existing crossing intertwines the toral actions and hence preserves total weight.
#check QuantumGroup.tensor_hasWeight
#check QuantumGroup.tensor_annihilated_E
#check QuantumGroup.hasWeight_map
-- For each simple-root factor the intertwining identity is proved
-- by homogeneous degree over ℚ(v). In the divided-power category,
-- tensor products of highest vectors are highest for every divided power.
#check QuantumGroup.Lusztig.RootFactor.generic_intertwining
#check QuantumGroup.Lusztig.Highest.tensor

-- (1.3.16–18) and Theorem 1.3.2 (Lusztig) · p. 21. Statement only for the comparison
-- with a separate classical representation category. Specialize at q = exp(πi/(mκ)),
-- where m is the ratio of squared root lengths. For κ ∉ ℚ the weight-module category
-- is semisimple, with dominant integral labels and tensor multiplicities given by characters.
-- Scalar extension of the integral form gives the specialized Hopf algebra.
-- Integral matrices act after specialization. The type-one modules are
-- closed under tensors and duals and forget fully faithfully.
#check QuantumGroup.Lusztig.Specialized
#check QuantumGroup.Lusztig.specializedCoproduct_dp
#check QuantumGroup.Lusztig.specializeRep
#check QuantumGroup.Lusztig.TypeOne.closed
#check QuantumGroup.Lusztig.TypeOne.fullyFaithful
-- For q² of infinite order every explicit sl₂ Weyl string is simple.
#check SlTwo.weylString_invariantSubspaces
-- At precisely BK's parameter, κ outside ℚ forces the square of q to have infinite order.
#check SlTwo.orderOf_exp_parameter_sq
#check SlTwo.irrational_weylString_simple
-- At finite type and infinite order the specialized weight category
-- is semisimple. Restriction to ordinary modules identifies all simple
-- classes and the tensor coefficients with those of the Weyl characters.
#check QuantumGroup.Lusztig.WeightModule.isSemisimpleCategory
#check QuantumGroup.Lusztig.WeightModule.restrict_isEquivalence
#check QuantumGroup.Lusztig.WeightModule.simpleClassEquiv
#check QuantumGroup.Lusztig.WeightModule.tensor_decomposition
#check QuantumGroup.Lusztig.WeightModule.characterRingEquiv
-- In rank one the strings exhaust the simples at this parameter.
#check SlTwo.Generic.datum
#check SlTwo.Generic.infiniteOrder
#check SlTwo.Generic.realizable
#check SlTwo.Generic.V
#check SlTwo.Generic.existsUnique_string
#check SlTwo.Generic.tensorStrings
#check SlTwo.Generic.clebschGordan
#check SlTwo.Generic.commute

-- Remark 1.3.3 · p. 21. The classical fusion ring does not characterize the monoidal
-- structure. The text states the ±κ equivalence criterion for slₙ. Its literal parameter
-- statement requires care since the displayed specialization is periodic in 1/κ.

/-! ## 1.4. Drinfeld’s category -/

-- Lemma 1.4.1 · pp. 21–22. Invariance gives [Δ(x),Ω]=0 for Ω=∑ aᵢ⊗aⁱ.
-- Each leg is primitive. For a symmetric form, Δ(Q)=Q⊗1+1⊗Q+2Ω.
#check LieTheory.splitCasimir_eq
#check LieTheory.splitCasimir_commute
#check LieTheory.splitCasimir_deltaLast
#check LieTheory.comul_casimirOfBasis
-- On a common eigenvector the eigenvalue is (cν−cλ−cμ)/2. For the invariant
-- form normalized so long roots have square 2, cλ=(λ,λ+2ρ). The calculation
-- works for any consistent scaling of the form and the dual basis.
#check LieTheory.splitCasimir_eigenvalue
-- A Cartan decomposition with normalized opposite root pairs gives the
-- highest-vector calculation. For sl₂ the scalar is μ(μ+2)/2.
#check LieTheory.casimirOfBasis_act_highest
#check LieTheory.invariantForm_pair_opposite
#check LieTheory.casimirOfBasis_act_shiftedNorm
#check LieTheory.slTwo_casimir_act_highest

-- Definition 1.4.2 · p. 22. A solution near zero with Ω₁₂-eigenvector v of eigenvalue λ
-- has the form t^(λ/κ)(v+r(t)), with r analytic and r(0)=0.
#check IsThreePointKZSolution
#check HasKZAsymptotic

-- Lemma 1.4.3 · p. 22. Statement only. If κ ∉ ℚ each such v determines a unique
-- solution on (0,1) with that asymptotic. Linearity gives the isomorphism φ₀ from the
-- solution space to the tensor product.

-- On a simultaneous eigenvector the solution is the product of the
-- two scalar powers. This checks the analytic remainder at zero without
-- any nonresonance hypothesis. General noncommuting residues remain.
open Complex in
theorem kz_jointEigenvector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (κ : ℂˣ) {A B : V →ₗ[ℂ] V} {v : V} {a b : ℂ} (ha : A v = a • v) (hb : B v = b • v) :
    ∃ f, IsThreePointKZSolution κ A B f ∧ HasKZAsymptotic κ a v f := by
  let s := a / (κ : ℂ)
  let u := b / (κ : ℂ)
  let g (z : ℂ) := z ^ s * (1-z) ^ u
  refine ⟨fun t => g t • v, ?_, ?_⟩
  · intro t ht
    have hx : (t:ℂ) ∈ slitPlane := by simp [ht.1]
    have hy : (1-(t:ℂ)) ∈ slitPlane := by simp [slitPlane, sub_pos.mpr ht.2]
    have dz : HasDerivAt g (g t * (s/t + u/((t : ℂ)-1))) (t : ℂ) := by
      have dx := (hasDerivAt_id' (t : ℂ)).cpow_const (c := s) hx
      have dy := ((hasDerivAt_id' (t : ℂ)).const_sub (1:ℂ)).cpow_const (c := u) hy
      convert dx.mul dy using 1
      have hn : (t:ℂ) ≠ 0 := slitPlane_ne_zero hx
      have hm : 1-(t:ℂ) ≠ 0 := slitPlane_ne_zero hy
      simp only [g, cpow_sub _ _ hn, cpow_sub _ _ hm, cpow_one]
      rw [show (t:ℂ)-1 = -(1-t : ℂ) by ring]
      field_simp
    convert dz.comp_ofReal.smul_const v using 1
    simp only [map_smul, ha, hb, smul_smul, ← add_smul]
    congr 1
    dsimp [s,u]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · refine ⟨fun t => ((1 - (t:ℂ)) ^ u) • v - v, ?_, by simp, 1, zero_lt_one, ?_⟩
    · have han : AnalyticAt ℂ (fun z : ℂ => (1-z) ^ u) 0 :=
        (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (by simp)
      have h' : AnalyticAt ℝ (fun t : ℝ => (1 - (t:ℂ)) ^ u) 0 := by
        change AnalyticAt ℂ _ (ofRealCLM 0) at han
        exact han.restrictScalars.comp (ofRealCLM.analyticAt 0)
      exact (h'.smul analyticAt_const).sub analyticAt_const
    · intro t _
      simp [g, s, mul_smul]

-- Remark 1.4.4 · p. 22. Poles may occur for rational κ. At 1 one obtains φ₁ using Ω₂₃;
-- both asymptotic isomorphisms intertwine the Lie algebra actions.

-- Theorem 1.4.5 (Drinfeld) · pp. 22–23. Statement only. For κ ∉ ℚ, finite-dimensional
-- complex g-modules with the ordinary tensor, associator φ₁φ₀⁻¹, and crossing
-- P exp(πiΩ/κ) form a braided tensor category.

-- The exponential factor is invertible and still intertwines every
-- operator commuting with the split Casimir. This applies to the
-- diagonal action, prior to the flip. The associator identities remain.
theorem kz_crossing_factor {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (κ : ℂˣ) {x Ω : R} (h : Commute x Ω) :
    let r := NormedSpace.exp ((Real.pi * Complex.I / (κ : ℂ)) • Ω)
    IsUnit r ∧ Commute x r := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  exact ⟨NormedSpace.isUnit_exp _, (h.smul_right _).exp_right⟩

-- Theorem 1.4.6 (Drinfeld, Kazhdan–Lusztig) · p. 23. Statement only. This KZ category
-- and the type-one quantum-group category at q = exp(πi/(mκ)) are braided equivalent.

-- Lemma 1.4.7 · p. 23. Statement only for the local horizontal extension.
-- On the configuration space of distinct zᵢ,
-- κ∂ᵢf = ∑ⱼ≠ᵢ Ωᵢⱼ f/(zᵢ−zⱼ) is flat: each fiber vector has a unique local horizontal
-- extension. The infinitesimal braid relation [Ω₁₂+Ω₁₃,Ω₂₃]=0 enters the curvature.
-- The Belavin–Drinfeld classification gives Ω/(z−w) as the singular part, up to equivalence.
#check LieTheory.splitCasimir_infinitesimal_braid
-- For symmetric residues satisfying the infinitesimal braid and disjointness
-- relations, the off-diagonal derivatives agree and the commutator vanishes.
-- This gives zero curvature on every finite configuration, with 1/κ in the residues.
#check LieTheory.KZ.bracket_zero
#check LieTheory.KZ.partial_coefficient
#check LieTheory.KZ.curvature_zero

-- Remark 1.4.8 · pp. 24–25. Solutions are translation invariant; under simultaneous
-- dilation by c they acquire the factor c^(∑ᵢ<ⱼ Ωᵢⱼ/κ) on the chosen branch.
-- Asymptotic collision rates prescribed by a binary tree X define a comparison φ_X
-- independent of the admissible approach curve.

-- Lemma 1.4.10 · pp. 25–27. Statement only. For each elementary reassociation X → Y
-- of four factors, its Drinfeld associator carries φ_X to φ_Y. These five triangles give
-- the pentagon; factorization at a collision reduces the comparison to three points.

end Chapter01
end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
