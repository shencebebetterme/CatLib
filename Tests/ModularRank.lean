/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:10:34 +08:00
-/
import CatLib.FusionCategory.Finiteness.ModularTwists
import CatLib.FusionCategory.Finiteness.WeaklyIntegral

/-! # Fixed-rank searches for categorical fusion and twist data -/

open CategoryTheory CatLib CatLib.FusionCenter
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
  {n : ℕ} (e : Fin n ≃ SimpleClass C)

include hm

example : (modularTwistVectors n).Finite ∧
    (fun i => twistScalar ℂ r (e i)) ∈ modularTwistVectors n :=
  ⟨modularTwistVectors_finite n,twistVector_mem r hm e⟩

example (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    (boundedFusionTables n (modularDimensionBound n)).Finite ∧
      categoryTable ℂ e ∈ boundedFusionTables n (modularDimensionBound n) :=
  ⟨boundedFusionTables_finite _ _,weaklyIntegral_modular_table_mem r hm hw e⟩

#print axioms period_dvd_galoisPeriodBound
#print axioms exponent_dvd_centerRankBound
#print axioms ribbonTwistLevel_dvd_rankBound
#print axioms modularTwistVectors_finite
#print axioms twistVector_mem
#print axioms modular_sMatrix_conjTranspose_mul
#print axioms modular_codegree_isIntegral
#print axioms finite_unitFraction_solutions
#print axioms exists_bound_of_dvd_sum
#print axioms modular_square_dvd_global
#print axioms weaklyIntegral_modular_dimension_bound
#print axioms boundedFusionTables_finite
#print axioms weaklyIntegral_modular_table_mem
