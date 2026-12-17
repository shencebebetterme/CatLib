/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:24:32 +08:00
-/
import CatLib.Modular.PremodularTwistBound
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open CategoryTheory CatLib CatLib.Vafa CatLib.FusionCenter
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*}
  [Category* C] [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C)

example (i : SimpleClass C) :
    IsIntegral ℤ ((∑ j, ribbonSimpleDimensionOver k r j ^ 2)^2 *
      ribbonSimpleDimensionOver k r i / (orderOf (twistUnit k r i) : ℕ)) :=
  twistOrder_divides_dimension_sq_mul_simple k r i

open scoped Classical in
-- The premodular period bound needs neither modularity nor D/dᵢ² integral.
example {z : k} (hz : z^2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2) :
    ∃ N : ℕ, 0 < N ∧ (Matrix.diagonal (twistScalar k r)) ^ N = 1 ∧ IsIntegral ℤ (z^5 / N) :=
  exists_premodular_twistMatrix_period k r hz

example (hm : r.IsModular k) {z : k} (hz : z^2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2) :
    IsIntegral ℤ (4 * (Fintype.card (SimpleClass C) : k) * z^5 /
      (orderOf (positiveGaussSum k r / z) : ℕ)) :=
  centralChargeOrder_divides_five_halves k r hm hz

-- Ordinary Rep(S₃) has simple dimensions 1, 1 and 2. The last
-- divisibility used by the printed proof fails for the degree-two simple.
example : ¬ IsIntegral ℤ (((1:ℚ)^2 + 1^2 + 2^2) / 2^2) := by
  intro h
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change (a : ℚ) = _ at ha
  have e : (2 : ℚ) * a = 3 := by rw [ha]; norm_num
  have : (2 : ℤ) * a = 3 := by exact_mod_cast e
  omega

#print axioms BasedRingData.exists_orthogonal_characters
#print axioms character_weighted_vafa
#print axioms character_twist_tmul
#print axioms FusionTable.Laws.twistOrder_dvd_casimir_sq
#print axioms period_of_codegrees
#print axioms character_casimir_eq_dualCodegree
#print axioms premodular_twistPeriod_divides_five_halves
#print axioms exists_premodular_twistMatrix_period
#print axioms weighted_vafa
#print axioms weighted_twist_tmul
#print axioms twistOrder_divides_dimension_sq_mul_simple
#print axioms twistPeriod_divides_dimension_multiple
#print axioms twistPeriod_divides_five_halves
#print axioms modular_twistPeriod_divides_five_halves
#print axioms exists_twistMatrix_period
#print axioms centralChargeOrder_divides_five_halves
