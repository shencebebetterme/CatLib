/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:39:44 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedCubic
public import CatLib.FusionCategory.Sphericalization.DimensionSpan
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Field-degree sphericality for a rank-four category with an invertible simple -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory IntermediateField SelfDualSphericalization
open scoped IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A nonunit invertible leaves at most a quadratic signed dimension field
in a nonspherical rank-four category. -/
theorem spherical_of_invertible_of_signed_degree_ge_three (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep)
    (degree : 3 ≤ Module.finrank ℚ (signedDimensionField sd)) : AdmitsSphericalStructure C := by
  by_contra ns
  have row := fixed_action_of_nonspherical sd e hu inv ns
  obtain ⟨r,_,_,cases,unit,gen,_⟩ := fixed_dimension_expansion sd e hu row
  change positiveLiftDimension sd (e 0) = 1 at unit
  change positiveLiftDimension sd (e 1) = (r:ℂ) at gen
  let a := positiveLiftDimension sd
  let v : Fin 3 → ℂ := ![1,a (e 2),a (e 3)]
  let W := Submodule.span ℚ (Set.range v)
  have mem (i : Fin 3) : v i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have one : (1:ℂ) ∈ W := mem 0
  have inc : (signedDimensionField sd).toSubalgebra.toSubmodule ≤ W := by
    rw [signedDimensionField_span,Submodule.span_le]
    rintro _ ⟨l,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective l
    fin_cases i
    · change positiveLiftDimension sd (e 0) ∈ W
      rwa [unit]
    · change positiveLiftDimension sd (e 1) ∈ W
      rw [gen]
      rcases cases with rfl | rfl
      · simpa using one
      · simpa using W.neg_mem one
    · exact mem 1
    · exact mem 2
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  have le : Module.finrank ℚ (signedDimensionField sd) ≤ Module.finrank ℚ W := Submodule.finrank_mono inc
  have lin : LinearIndependent ℚ v := linearIndependent_iff_card_le_finrank_span.mpr (by
    rw [Fintype.card_fin]
    exact degree.trans le)
  exact ns (spherical_of_invertible_of_independent_dimensions sd e hu inv lin)

/-- In particular this conclusion holds whenever the ordinary Frobenius–Perron
global dimension has degree at least three, because it lies in the signed field. -/
theorem spherical_of_invertible_of_perron_degree_ge_three (sd : SelfDualSimples C)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep)
    (degree : 3 ≤ Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯) : AdmitsSphericalStructure C := by
  let := (signedDimensionField_finite sd).1
  apply spherical_of_invertible_of_signed_degree_ge_three sd e hu inv
  exact degree.trans (finrank_le_of_le_right (adjoin_simple_le_iff.mpr (perron_mem_signedDimensionField sd)))

end CatLib.RankFour
