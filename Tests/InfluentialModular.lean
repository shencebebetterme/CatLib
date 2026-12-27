/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:33:39 +08:00
-/
import papers.P1988_Verlinde_FusionRulesAndModularTransformations.Main
import papers.P1988_Vafa_ClassificationOfConformalTheories.Main
import papers.P2002_Muger_StructureOfModularCategories.Main
import papers.P2016_Shimizu_NondegeneracyConditions.Main
import papers.P2002_Etingof_VafaTheorem.Main
import papers.P1994_Coste_Gannon_GaloisSymmetry.Main
import papers.P1996_Bantay_FrobeniusSchurIndicator.Main
import papers.P2005_Ng_Schauenburg_HigherIndicators.Main
import papers.P2006_Ng_Schauenburg_IndicatorsAndExponents.Main
import papers.P2008_Ng_Schauenburg_CongruenceSubgroups.Main
import papers.P2001_Bantay_KernelOfModularRepresentation.Main
import papers.P2012_Dong_Lin_Ng_CongruenceProperty.Main
import papers.P2013_BruillardEtAl_RankFiniteness.Main
import CatLib.TensorCategory.Braided.CentralizerDimension

/-! # Clients for the modular papers

The examples use the paper reader alone. The final block audits each
selected endpoint, including results already proved elsewhere in CatLib.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib CatLib.FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

section Factorization
universe u

-- The restricted twists on the two factors give a ribbon category equivalent to C.
section Splitting
open DeligneTensorProduct ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory fusionProductCategory productBraiding
example {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)}
    [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) (nd : IsMugerNondegenerate S.Category) (r : RibbonStructure C) :
    ∃ t : RibbonStructure (FusionProduct k S.Category S.centralizer.Category),
      RibbonStructure.EquivalentOver k r t := by
  obtain ⟨t, _, ht⟩ := S.mugerRibbonSplitting nd r
  exact ⟨t, ht⟩
end Splitting

example (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)}
    [Category.{u} C] [BraidedFusionCategory k C] (r : RibbonStructure C)
    (h : r.IsModular k) : r.PrimeProduct k :=
  r.prime_decomposition k h

-- Factorizability rules out transparent extensions of the unit even
-- when C is not semisimple. The conclusion is an object isomorphism.
example (k : Type u) [Field k] (C : Type (u+1))
    [Category.{u} C] [TensorCategory k C] [BraidedCategory C]
    {Q : Type (u+1)} [Category.{u} Q] [Abelian Q] [Linear k Q]
    (T : DeligneTensorProduct.{u,u+1} k C C Q)
    (h : IsFactorizable k C T) (X : C) (tr : ∀ Y, Centralizes X Y) :
    ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C) :=
  (congrFun (trivialMuger_of_factorizable k C T h) X).mp (fun Y _ => tr Y)

-- No semisimplicity, ribbon structure or restriction on the characteristic.
example (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
    {Q : Type (u+1)} [Category.{u} Q] [Abelian Q] [Linear k Q]
    (T : DeligneTensorProduct.{u,u+1} k C C Q)
    (ff : (centerLift k C T).FullyFaithful) :
    (centerLift k C T).IsEquivalence :=
  (factorizable_iff_fullyFaithful k C T).mpr ⟨ff⟩

-- Theorem 4.9 recovers the full subcategory in the factorizable case.
example (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C] {S : ObjectProperty C}
    (h : IsTensorSubcategory S) {Q : Type (u+1)} [Category.{u} Q]
    [FiniteTensorCategory k Q] (T : DeligneTensorProduct.{u,u+1} k C C Q)
    (e : IsFactorizable k C T) :
    tensorJoin S (braidedCentralizer ⊤) = S :=
  (h.double_centralizer k).symm.trans (RelativeCenter.double_centralizer k h T e)

-- The two equivalent tests of trivial Müger center use the same braiding.
example (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1))
    [Category.{u} C] [BraidedFusionCategory k C] {Q : Type (u+1)} [Category.{u} Q]
    [Abelian Q] [Linear k Q] (T : DeligneTensorProduct.{u,u+1} k C C Q)
    (r : RibbonStructure C) :
    (centerLift k C T).IsEquivalence ↔ r.IsModular k :=
  (r.isModular_iff_isFactorizable k T).symm

-- Existence uses no splitting field, simple unit or braiding.
example (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteMultitensorCategory k C] :
    HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C)) := hasCoend_of_finiteTensor k C

-- Start with no choice of coend and recover the criterion for the canonical pairing.
example (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
    {Q : Type (u+1)} [Category.{u} Q] [Abelian Q] [Linear k Q]
    (T : DeligneTensorProduct.{u,u+1} k C C Q) :
    letI := hasCoend_of_finiteTensor k C
    IsIso (pairingTranspose (coendPairing C)) ↔
      Function.Bijective (pairingMap (coendPairing C)) := by
  let := hasCoend_of_finiteTensor k C
  exact (shimizu_tfae k T).out 1 3

example (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
    [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))]
    (h : Function.Injective (pairingMap (coendPairing C))) :
    IsMugerNondegenerate C ∧ IsUnimodularCategory C :=
  ⟨isMugerNondegenerate_of_injective_pairingMap k h, isUnimodular_of_injective_pairingMap k h⟩

section SuppliedData
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C] {F : C} {ω : F ⊗ F ⟶ 𝟙_ C}

-- No choice of HasCoend, abelian structure on P or canonical extension is needed.
example {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : TensorCategory.IsRightCoendPairing F i ω)
    {P : Type (u+1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {T : C ⥤ C ⥤ P} {G : P ⥤ Center C} (hG : TensorCategory.IsFactorizationFunctor k T G) :
    (IsIso (pairingTranspose ω) ↔ G.IsEquivalence) ∧
      (G.IsEquivalence ↔ Function.Bijective (pairingMap ω)) :=
  ⟨(h.shimizu_tfae k hG).out 1 2, (h.shimizu_tfae k hG).out 2 3⟩

example {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (h : TensorCategory.IsLeftCoendPairing F i ω) :
    Function.Bijective (pairingMap ω) ↔ IsMugerNondegenerate C :=
  h.weaklyFactorizable_iff_muger k

example {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : TensorCategory.IsRightCoendPairing F i ω) :
    IsIso (pairingTranspose ω) ↔
      ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
        (T : C ⥤ C ⥤ P) (G : P ⥤ Center C),
        TensorCategory.IsFactorizationFunctor k T G ∧ G.IsEquivalence :=
  (h.toLeft.nondegenerate_iff_muger k).trans
    (TensorCategory.exists_factorizationEquivalence_iff_muger k).symm

end SuppliedData
end Factorization

section ComplexModular
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "P" => r.toBraidingTwist.toPivotal
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r

include hm

-- The same signed permutation works for every proposed modular invariant.
example {δ : ℂ} (hδ : δ ^ 2 = ∑ i : L, ribbonSimpleDimensionOver ℂ r i ^ 2)
    (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, ∃ ε : L → ℂ,
      (∀ a i, σ (r.sMatrix ℂ i a / δ) = ε a * (r.sMatrix ℂ i (π a) / δ)) ∧
      ∀ Z : Matrix L L ℕ, Commute (r.sMatrix ℂ) (Z.map (Nat.cast : ℕ → ℂ)) →
        ∀ i j, ε i ≠ ε j → Z i j = 0 := by
  obtain ⟨π, ε, _, move, parity⟩ := ribbon_galois_parity ℂ r hm hδ σ
  exact ⟨π, ε, move, fun Z h i j ne => Classical.byContradiction fun nz => ne ((parity Z h i j).2 nz)⟩

-- The modular sum must vanish when there is no identification with the dual.
example (a : L) (h : ¬ Nonempty (a.rep ≅ a.repᘁ)) :
    (∑ i : L, ∑ j : L, (fusionMultiplicity ℂ i.rep j.rep a.rep : ℂ) *
      (t i / t j) ^ 2 * (d i * d j)) = 0 := by
  change ribbonIndicatorNumerator ℂ r 2 a = 0
  rw [← modular_secondIndicator r hm a, secondIndicator_of_not_selfDual P a.rep h, mul_zero]

-- The simple representatives detect the full rotation period, with the
-- same convention for the dual as the Bantay formula.
example (n : ℕ) :
    (∀ a : L, LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P a.rep n) = d a) ↔
      ∀ V : C, LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P V n) =
        pivotalDimension ℂ P V :=
  (ribbonTwistLevel_dvd_iff_simple_rotation r hm n).symm.trans
    (ribbonTwistLevel_dvd_iff_rotation r hm n)

-- The projective kernel and the entire family of rotation traces give
-- the same period test, including for non-simple objects.
example (n : ℕ) :
    CongruenceSubgroup.Gamma (n+1) ≤ (ribbonProjectiveRepresentation r hm).ker ↔
      ∀ V : C, LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P V n) =
        pivotalDimension ℂ P V :=
  (ribbon_projective_gamma_le_ker_iff r hm (n+1)).trans
    (ribbonTwistLevel_dvd_iff_rotation r hm n)

-- The image of the vacuum supplies the projective scalar in Galois symmetry.
example (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, ∀ i, σ (σ (t i)) = t (π i) / t (π (fusionUnitClass ℂ)) := by
  obtain ⟨π, _, move⟩ := ribbon_galois_twist_ratios r hm σ
  exact ⟨π, fun i => by simpa only [twistScalar_vacuum, div_one] using move i (fusionUnitClass ℂ)⟩

end ComplexModular

#print axioms fusionMatrix_conjugation_over
#print axioms categorical_verlinde_over
#print axioms Vafa.simpleTwist_isOfFinOrder
#print axioms normalizedGaussSum_isOfFinOrder
#print axioms ClosedSimpleClasses.doubleCentralizer_of_ambient_nondegenerate
#print axioms ClosedSimpleClasses.categoricalDim_mul_centralizer_spherical
#print axioms ClosedSimpleClasses.nondegenerate_centralizer_iff
#print axioms ClosedSimpleClasses.mugerBraidedEquivalence
#print axioms ClosedSimpleClasses.mugerBraidedEquivalenceExterior
#print axioms DeligneTensorProduct.productEnd
#print axioms DeligneTensorProduct.eq_productEnd_iff
#print axioms ClosedSimpleClasses.multiplication_twist
#print axioms ClosedSimpleClasses.muger_map_productEnd
#print axioms ClosedSimpleClasses.muger_exists_productRibbon
#print axioms ClosedSimpleClasses.mugerRibbonEquivalence
#print axioms ClosedSimpleClasses.mugerRibbonSplitting
#print axioms fusionCategory_center_of_nondegenerate
#print axioms RibbonStructure.isModular_iff_trivialMuger
#print axioms ClosedSimpleClasses.doubleCentralizerOver
#print axioms ClosedSimpleClasses.modular_centralizer
#print axioms ClosedSimpleClasses.multiplicationEquivOver
#print axioms ClosedSimpleClasses.rank_lt_of_ne_top
#print axioms RibbonStructure.IsPrimeModular
#print axioms RibbonStructure.PrimeProduct
#print axioms RibbonStructure.prime_decomposition
#print axioms DeligneTensorProduct.jointlyEpic_of_swap
#print axioms DeligneTensorProduct.sum_of_swap
#print axioms trivialMuger_of_fullyFaithful
#print axioms trivialMuger_of_factorizable
#print axioms isFactorizable_iff_muger
#print axioms RibbonStructure.isModular_iff_isMugerNondegenerate_over
#print axioms casimir_mate
#print axioms casimir_tensor
#print axioms isOfFinOrder_of_log_eq_zero
#print axioms Vafa.simple_of_eigenvalue
#print axioms Vafa.weight_bound
#print axioms Vafa.Lower.square
#print axioms Vafa.scalar_torsion
#print axioms HasFiniteLength.central_unipotent
#print axioms Vafa.casimir_unipotent
#print axioms Vafa.monodromy_unipotent
#print axioms Vafa.quasi_unipotent

#print axioms Vafa.twistUnit_isOfFinOrder
#print axioms modular_twistPeriod_divides_five_halves
#print axioms centralChargeOrder_divides_five_halves

#print axioms BraidingPeriod.of_separator
#print axioms BraidingPeriod.uniform_iff
#print axioms BraidingPeriod.leastPeriod_spec
#print axioms quasiExponent_spec
#print axioms QuasiExponent.categorical
#print axioms quasiExponent_center
#print axioms quasiExponent_dual
#print axioms multifusionCategory_center
#print axioms monodromy_period
#print axioms quasiExponent_semisimple
#print axioms ModularDatum.galois_columns
#print axioms ribbon_galois_signed_permutation
#print axioms ribbon_galois_parity
#print axioms modular_secondIndicator
#print axioms secondIndicator_of_not_selfDual
#print axioms secondIndicator_selfDual
#print axioms cyclicRotationTrace_iso
#print axioms cyclicRotationLinear_pow
#print axioms cyclicRotationTrace_pow_integral
#print axioms cyclicRotationTrace_conj
#print axioms CatLib.induction_twist_trace_rotation
#print axioms higherGaussSum_center
#print axioms regularIndicator_eq_dimension_iff
#print axioms frobeniusSchurExponent_dvd_iff
#print axioms modular_rotationIndicator
#print axioms ribbonTwistLevel_dvd_iff_rotation
#print axioms center_gamma_le_ker_iff
#print axioms ribbon_projective_gamma_le_ker_iff
#print axioms ribbon_projective_range_finite
#print axioms center_ker_inf_gammaOne
#print axioms ribbon_projective_ker_inf_gammaOne
#print axioms ribbonTwistLevel_dvd_rankBound
#print axioms centerSquaredTwistSymmetry
#print axioms ribbon_galois_twist_ratios
#print axioms CubicMultiplier.trivial
#print axioms ribbon_galois_normalized_twists
#print axioms squaredGaloisSymmetry
#print axioms categoricalCauchy_cyclotomic
#print axioms ModularRankModel.finite
#print axioms finite_modular_family_of_rank_le

-- Theorem 4.2 in the finite tensor case, arbitrary characteristic.
#print axioms section_tensor
#print axioms sections_disjoint
#print axioms factorizable_of_trivialMuger
#print axioms isFactorizable_iff_muger_finite
#print axioms factorizable_iff_fullyFaithful
#print axioms hasCoend_of_finiteTensor
#print axioms existsUnique_coendPairing
#print axioms exists_rightCoendPairing
#print axioms exists_leftCoendPairing
#print axioms TensorCategory.IsFactorizationFunctor.centerLiftIso
#print axioms TensorCategory.exists_factorizationEquivalence_iff_muger
#print axioms TensorCategory.IsRightCoendPairing.shimizu_tfae
#print axioms TensorCategory.IsLeftCoendPairing.weaklyFactorizable_iff_muger
#print axioms shimizu_tfae
#print axioms isMugerNondegenerate_of_injective_pairingMap
#print axioms isUnimodular_of_injective_pairingMap
#print axioms RibbonStructure.isModular_iff_injective_pairingMap
#print axioms RibbonStructure.isModular_iff_isFactorizable

-- Shimizu, Lemma 4.8 and Theorem 4.9.
#print axioms FiniteFactorization.exact_of_exhaustion
#print axioms FiniteFactorization.dimension_of_exhaustion
#print axioms IsTensorSubcategory.fpDimension
#print axioms IsTensorSubcategory.fpDimension_inclusion
#print axioms IsTensorSubcategory.meet
#print axioms IsTensorSubcategory.join
#print axioms IsTensorSubcategory.join_le
#print axioms IsTensorSubcategory.dimension_of_image
#print axioms IsTensorSubcategory.join_dimension_of_closed
#print axioms IsTensorSubcategory.join_dimension
#print axioms IsTensorSubcategory.image_join_dimension
#print axioms RelativeCenter.common_eq
#print axioms RelativeCenter.centralizer_tensor
#print axioms RelativeCenter.sections_exhaust
#print axioms RelativeCenter.centralizer_dimension
#print axioms RelativeCenter.double_centralizer
#print axioms FusionCenter.positivePart_dim
#print axioms FusionCenter.negativePart_dim
#print axioms FusionCenter.section_intersection
#print axioms FusionCenter.section_join_centralizer
#print axioms IsTensorSubcategory.muger_tensor
#print axioms IsTensorSubcategory.centralizer_dimension
#print axioms IsTensorSubcategory.double_centralizer
