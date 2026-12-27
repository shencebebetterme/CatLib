/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:14:47 +08:00
-/
import CatLib.FusionCategory.Grading.TensorOrder
import CatLib.FusionCategory.Grading.NilpotentOrder
import CatLib.FusionCategory.Deligne.Generators
import CatLib.FusionCategory.Grading.InvertibleGenerators
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.FaithfulCenter
import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Center
import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Intersection
import CatLib.FusionCategory.Grading.FirstOccurrence
import CatLib.FusionCategory.Grading.RotationBound
import CatLib.HopfAlgebra.Skew.OrbitFailure
import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Generator

/-! # Client checks for simple generators and tensor order -/

open CategoryTheory CatLib
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

-- The two grading groups need not live in the same universe.
example {G H : Type*} [Group G] [Group H] (γ : FusionGrading k C G) (δ : FusionGrading k C H)
    (h : γ.IsUniversal) (hd : δ.IsFaithful _) :
    ∃! f : G →* H, Function.Surjective f ∧
      ∀ g X, Simple X → γ.component k C g X → δ.component k C (f g) X := by
  obtain ⟨f,hf,uniq⟩ := h.lift δ
  exact ⟨f,⟨FusionGrading.surjective_of_map_degree hd hf,
    (FusionGrading.map_degree_iff _).mp hf⟩,
    fun e he => uniq e ((FusionGrading.map_degree_iff _).mpr he.2)⟩

#print axioms fusionUniversalGrading_isUniversal
#print axioms FusionGrading.IsUniversal.unique_equiv
#print axioms FusionGrading.IsUniversal.neutral
#print axioms FusionGrading.IsUniversal.characterEquiv_spec
#print axioms FusionGrading.IsUniversal.invertibleCharacterEquiv_spec
#print axioms adjoint_pointed_centralizers
#print axioms simple_and_pointedSubcategory_iff

-- No braiding or nilpotence is needed in this direction.
example {X : C} [Simple X] (h : IsTensorGenerator X) :
    IsCyclic (fusionUniversalGradingGroup k C) ∧
      Nat.card (fusionUniversalGradingGroup k C) ∣ simpleTensorOrder k X :=
  ⟨isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, h.zpowers_degree k⟩, h.universalCard_dvd k⟩

-- In a braided nilpotent category we may take any representative over a generator.
example [BraidedCategory C] (nil : IsNilpotentFusion C) (i : SimpleClass C)
    (h : Subgroup.zpowers ((fusionUniversalGrading k C).degree i) = ⊤) :
    IsTensorGenerator i.rep := by
  apply (isTensorGenerator_iff_zpowers_degree k nil i.rep).mpr
  rwa [SimpleClass.of_rep]

#print axioms BasedRingData.eq_univ_of_meets_degrees
#print axioms IsTensorGenerator
#print axioms isTensorGenerator_iff_singleton
#print axioms FusionGrading.orderOf_dvd_of_unit_map
#print axioms IsTensorGenerator.zpowers_degree
#print axioms isTensorGenerator_iff_zpowers_degree
#print axioms BasedRingData.mem_commutatorSupport_iff
#print axioms IsTensorSubcategory.eq_top_of_meets_degrees
#print axioms tensorGenerates_iff_degrees
#print axioms simpleTensorOrder_spec
#print axioms FusionGrading.degree_order_dvd
#print axioms TensorGenerates.closure_degrees
#print axioms IsTensorGenerator.universalCard_dvd
#print axioms IsTensorGenerator.card_of_selfDual
#print axioms universalExponent_dvd
#print axioms exists_simple_tensorGenerator_iff_isCyclic
#print axioms TensorGenerates.exponent_dvd_lcm
#print axioms TensorGenerates.exponent_dvd_two

-- Corollaries 4.3, 4.4(ii) and Lemma 4.5.
#print axioms simpleTensorOrder_eq_one_iff
#print axioms simpleTensorOrder_two_of_selfDual
#print axioms ClosedSimpleClasses.degree_dvd_return
#print axioms ClosedSimpleClasses.nilpotent_induction
#print axioms ClosedSimpleClasses.unit_of_coprime_return
#print axioms ClosedSimpleClasses.primePower_of_returns
#print axioms IsNilpotentFusion.prime_dvd_of_tensorOrder
#print axioms IsNilpotentFusion.even_of_selfDual
#print axioms IsNilpotentFusion.primePower_of_tensorOrders
#print axioms FusionGrading.tensorOrder_two_of_rank_one

-- Lemma 4.6, both directions for a simple pair.
#print axioms Subgrading.order_dvd_universal
#print axioms PairSupport.full_of_coprime
#print axioms PairLabels.generates_of_coprime
#print axioms PairLabels.coprime_of_generator
#print axioms PairLabels.generates_iff
#print axioms DeligneTensorProduct.simple_pair_generator_iff

-- Corollary 4.9.
#print axioms universal_invertibles
#print axioms IsTensorGenerator.invertibles_cyclic
#print axioms exists_simple_generator_iff_invertibles_cyclic

-- Example 4.2. Faithfulness is tensor generation.
#print axioms FiniteFunctions.characterMap_injective
#print axioms FiniteFunctions.fourierOfPairing
#print axioms FiniteFunctions.fourierOfPairing_apply
#print axioms FiniteFunctions.cyclicFourier
#print axioms HopfImage.quotient_bijective_of_generator
#print axioms HopfImage.cyclic_hopf_center

-- Proposition 3.5. Scalar criterion and the injective action case.
#print axioms IsRightCoidealSubalgebra
#print axioms FiniteModuleRep.rightKernel.mem_iff
#print axioms FiniteModuleRep.rightKernel.le_iff
#print axioms FiniteModuleRep.rightCenter.scalar
#print axioms FiniteModuleRep.rightCenter.trivial_of_scalar
#print axioms FiniteModuleRep.rightCenter.le_iff_scalar
#print axioms FiniteModuleRep.rightCenter.le_iff_character
#print axioms FiniteModuleRep.rightCenter.le_bot_of_injective

-- Preprint Corollary 3.6 and published Corollary 3.4.
#print axioms FiniteModuleRep.GradingCenter.tensor_ext
#print axioms FiniteModuleRep.GradingCenter.action
#print axioms FiniteModuleRep.GradingCenter.homogeneous
#print axioms FiniteModuleRep.GradingCenter.inclusion
#print axioms FiniteModuleRep.GradingCenter.injective
#print axioms FiniteModuleRep.GradingCenter.central
#print axioms FiniteModuleRep.rightCoideal_range
#print axioms FiniteModuleRep.GradingCenter.le_rightCenter
#print axioms FiniteModuleRep.rightKernel.mul_tensor
#print axioms FiniteModuleRep.rightKernel.of_mono
#print axioms FiniteModuleRep.GradingCenter.adjoint
#print axioms FiniteModuleRep.GradingCenter.equal_scalars
#print axioms FiniteModuleRep.GradingCenter.mem_iff
#print axioms FiniteModuleRep.GradingCenter.intersection
#print axioms FiniteModuleRep.GradingCenter.universal_center

-- Definition 3.1, Remarks 3.2–3.3 and Lemma 3.7.
#print axioms PositiveBasis.first_positive_le_card
#print axioms BasedRingData.short_return
#print axioms BasedRingData.powerGenerates_iff_short
#print axioms BasedRingData.powerGenerates_iff_irreducible
#print axioms simpleTensorOrder_eq_two_iff
#print axioms short_tensor_return
#print axioms tensorOrder
#print axioms tensorOrder_spec
#print axioms tensorOrder_eq_simple
#print axioms tensorOrder_le_rank
#print axioms simpleTensorOrder_le_rank
#print axioms isTensorGenerator_iff_short_powers
#print axioms isTensorGenerator_iff_irreducible
#print axioms exists_generator_of_unique_maximal
#print axioms ClosedSimpleClasses.universalInclusion_component
#print axioms exists_universalInclusion_preimage

-- Remark 3.2. The indicator bound.
#print axioms simpleTensorOrder_le_of_rotation
#print axioms rotationExponent
#print axioms simpleTensorOrder_le_rotationExponent
#print axioms rotationExponent_eq
#print axioms simpleTensorOrder_le_exponent

-- Proposition 3.5. Testing categorical faithfulness on a simple orbit module.
#print axioms SkewHopf.hopfAlgebra
#print axioms SkewHopf.Functions.involutive
#print axioms SkewHopf.Functions.semisimple
#print axioms SkewHopf.Functions.orbit_single
#print axioms SkewHopf.Functions.trivial_leftKernel
#print axioms SkewHopf.Functions.generates
#print axioms SkewHopf.Functions.simple
#print axioms SkewHopf.Functions.shift_coideal
#print axioms SkewHopf.Functions.shift_le
#print axioms SkewHopf.Functions.shift_not_central
#print axioms SkewHopf.Functions.OrbitFailure.free
#print axioms SkewHopf.Functions.OrbitFailure.generated
#print axioms SkewHopf.Functions.OrbitFailure.q_mem
#print axioms SkewHopf.Functions.OrbitFailure.noncentral
#print axioms SkewHopf.Functions.OrbitFailure.dimension
#print axioms SkewHopf.Functions.OrbitFailure.counterexample

-- Centrality under either of two additional conditions.
#print axioms adjoint_power_class
#print axioms IsTensorGenerator.adjoint_mem
#print axioms FiniteModuleRep.rightKernel.support_iff
#print axioms FiniteModuleRep.GradingCenter.le_of_normal
#print axioms FiniteModuleRep.GradingCenter.eq_of_normal
#print axioms FiniteModuleRep.GradingCenter.range_le_of_generator
#print axioms FiniteModuleRep.GradingCenter.central_of_normal
#print axioms FiniteModuleRep.GradingCenter.central_of_generator
#print axioms FiniteModuleRep.GradingCenter.range_iff_central
