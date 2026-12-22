/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:14:47 +08:00
-/
import CatLib.FusionCategory.Grading.TensorOrder

/-! # Client checks for simple generators and tensor order -/

open CategoryTheory CatLib
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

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
