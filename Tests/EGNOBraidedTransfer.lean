/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:49:16 +08:00
-/
import CatLib.FusionCategory.SuperWitt.BurnsideTransfer
import CatLib.FusionCategory.Dimension.BurnsideRibbon

open CatLib CategoryTheory CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {C : Type 1} [Category.{0} C]
    [BraidedFusionCategory k C]

example (integral : IsIntegralFusion (C := C) k) (d : SimpleClass C → ℕ)
    (dim : ∀ i, fusionFPDim k i.rep = d i) :
    ∃ s : RibbonStructure C, ∀ i : SimpleClass C, ribbonTrace k s i.rep (𝟙 _) = d i :=
  integral.exists_positive_ribbon d dim

example (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) k)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 1 < p ^ a * q ^ b)
    (total : fusionGlobalFPDim (C := C) k = (p ^ a * q ^ b : ℕ)) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass k ∧ IsTensorInvertible i.rep :=
  exists_invertible_of_two_prime_dimension_of_charZero k nd integral hp hq large total

example (s : SuperCenter k C) (integral : IsIntegralFusion (C := C) k)
    {p a : ℕ} (prime : p.Prime) (odd : 2 < p) (pos : 0 < a)
    (i : SimpleClass C) (dim : fusionFPDim k i.rep = (p^a : ℕ)) :
    HasNontrivialTannakianSubcategory k C :=
  s.exists_tannakian_of_prime_power_of_charZero integral prime odd pos i dim

#print axioms BraidedFusionCategory.exists_complex_form
#print axioms CommonBraidedForm.centralizes
#print axioms CommonBraidedForm.fpDim
#print axioms CommonBraidedForm.integral
#print axioms CommonBraidedForm.nondegenerate_iff
#print axioms CommonBraidedForm.tannakian
#print axioms CommonBraidedForm.descend_twist
#print axioms CommonBraidedForm.ribbon_of_lift
#print axioms IsWeaklyIntegralFusion.exists_positive_ribbon
#print axioms IsIntegralFusion.exists_positive_ribbon
#print axioms FusionCenter.integral_coprime_link_of_charZero
#print axioms exists_symmetric_of_prime_power_simple_of_charZero
#print axioms tannakian_or_sVec_of_two
#print axioms slight_or_tannakian_of_center_two
#print axioms IsIntegralFusion.simple_dimension_dvd_of_charZero
#print axioms SuperCenter.exists_tannakian_of_prime_power_of_charZero
#print axioms exists_invertible_of_two_prime_dimension_of_charZero
#print axioms SuperCenter.exists_tannakian_of_two_invertibles_of_charZero
