/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:22:29 +08:00
-/
module

import CatLib.FusionCategory.Grading.AdjointIndex
import CatLib.FusionCategory.Grading.UniversalInclusion
import CatLib.FusionCategory.Grading.IndexDivisibility

/-! # Dominant restrictions and transport of the universal grading -/

open CategoryTheory MonoidalCategory CatLib
open scoped Classical
noncomputable section
attribute [local instance] FusionGrading.neutralFusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (F : D ⥤ C) [F.Additive] [F.Monoidal] (dom : IsDominant F)

local notation "u" => fusionUniversalGrading k D
local notation "v" => fusionUniversalGrading k C
local notation "A" => FusionGrading.Component (u) 1
local notation "B" => FusionGrading.Component (v) 1

-- A single projection test controls all grading groups.
example (γ : FusionGrading k C G)
    (h : ∀ X : D, adjointSubcategory ⊤ X → adjointSubcategory ⊤ (F.obj X)) :
    γ.LiftsDegrees F :=
  γ.lifts_of_liftsUniversal F ((FusionGrading.liftsUniversal_iff_adjoint k F).mpr h)

include dom in
-- This test does not assume `F.Faithful` or `F.Linear k`.
example : fusionGlobalFPDim (C := B) k ≤ fusionGlobalFPDim (C := A) k := by
  have p := zero_lt_one.trans_le (one_le_fusionGlobalFPDim k (B))
  exact (one_le_div p).mp (dom.one_le_adjoint_index k)

include dom in
-- Equality of dimensions gives the equivalence of the actual restriction.
example [F.Linear k] (e : fusionGlobalFPDim (C := A) k = fusionGlobalFPDim (C := B) k) :
    ∃ l : (v).LiftsDegrees F, (IsDominant.adjointRestriction k F l).IsEquivalence := by
  apply (dom.adjoint_index_lt_two_iff k).mp
  rw [e,div_self (zero_lt_one.trans_le (one_le_fusionGlobalFPDim k (B))).ne']
  norm_num

include dom in
-- A grading with arbitrary grading group lifts in the coprime case.
example (γ : FusionGrading k C G) {n : ℕ}
    (e : fusionGlobalFPDim (C := A) k / fusionGlobalFPDim (C := B) k = n)
    (cop : n.Coprime (Nat.card (fusionUniversalGradingGroup k C))) :
    γ.LiftsDegrees F :=
  γ.lifts_of_liftsUniversal F (dom.liftsUniversal_of_coprime k e cop)

#print axioms CatLib.PositiveBasis.Grading.factor_iff_ker_le
#print axioms CatLib.BasedRingData.quotientGrading_universal
#print axioms CatLib.FusionGrading.factor_iff_neutral_le
#print axioms CatLib.FusionGrading.IsUniversal.iff_neutral
#print axioms CatLib.ClosedSimpleClasses.universalInclusion_injective_iff
#print axioms CatLib.FusionGrading.exists_component_iff_neutral_tensor_rightDual
#print axioms CatLib.FusionGrading.liftsDegrees_iff_adjoint
#print axioms CatLib.FusionGrading.LiftsDegrees.map_comp
#print axioms CatLib.IsDominant.imageGrading_neutral
#print axioms CatLib.IsDominant.imageGrading_universal_iff
#print axioms CatLib.IsDominant.liftsDegrees_iff_factors
#print axioms CatLib.IsDominant.universalQuotientEquiv_comp
#print axioms CatLib.IsDominant.universalMap_ker
#print axioms CatLib.IsDominant.universalExtension
#print axioms CatLib.FusionGrading.dominant_restrictComponent_iff
#print axioms CatLib.FusionGrading.induced_component_dominant
#print axioms CatLib.FusionGrading.inducedNeutral_dominant
#print axioms CatLib.FusionGrading.inducedNeutral_index
#print axioms CatLib.FusionGrading.inducedNeutral_isEquivalence_iff_index
#print axioms CatLib.FusionGrading.inducedNeutral_isEquivalence_iff_unit
#print axioms CatLib.weightedRegularHom_isIntegral
#print axioms CatLib.FusionGrading.degreeKernel_pow_dvd
#print axioms CatLib.IsDominant.adjoint_index_isIntegral
#print axioms CatLib.IsDominant.adjoint_index_gap
#print axioms CatLib.IsDominant.adjoint_dim_eq_iff
#print axioms CatLib.IsDominant.liftsUniversal_of_coprime
#print axioms CatLib.IsDominant.adjoint_index_lt_two_iff
