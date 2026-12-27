/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:20:53 +08:00
-/
import papers.P1989_Moore_Seiberg_ClassicalAndQuantumCFT.Main
import papers.P1994_Beauville_ConformalBlocks.Main
import papers.P1994_Lyubashenko_MappingClassGroups.Main
import papers.P2000_Bantay_VerlindeGeneralizations.Main
import papers.P2018_Ng_Schopieray_Wang_HigherGaussSums.Main
import papers.P1991_Reshetikhin_Turaev_ThreeManifoldInvariants.Main
import CatLib.ModularFunctor.TorusCongruence

/-! # Applications of the surface formulas and audits of the reader -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter CatLib.ModularFunctor
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)

include hm

-- An empty torus has one state per isomorphism class of simples.
example : Module.finrank ℂ (𝟙_ C ⟶ surfaceObject (C := C) ℂ 1 []) =
    Fintype.card (SimpleClass C) := by
  have h := surfaceBlock_verlinde ℂ r hm 1 []
  have nz (i : SimpleClass C) : ribbonSimpleDimensionOver ℂ r i ^ 2 ≠ 0 :=
    pow_ne_zero _ (ribbonSimpleDimensionOver_ne_zero ℂ r i)
  simp only [List.map_nil, List.prod_nil, mul_one, pow_one,
    mul_div_cancel₀ _ (nz _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [mul_comm] at h
  exact_mod_cast mul_right_cancel₀ (ribbonGlobalDimension_ne_zero_over ℂ r hm) h

-- At a coprime index the Gauss sum has a well-defined phase.
example (m : ℕ) (h : m.Coprime (ribbonTwistLevel r)) :
    ‖higherGaussSum r m / (‖higherGaussSum r m‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (higherGaussSum_ne_zero_of_coprime r hm m h))

-- The same nonvanishing conclusion for a signed index.
example (m : ℤ) (h : m.natAbs.Coprime (ribbonTwistLevel r)) :
    ‖higherCentralCharge r m‖ = 1 := by
  rw [higherCentralCharge,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (integerGaussSum_ne_zero r hm m h))

omit hm in
example {X Y : Witt.Model ℂ} [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {a : RibbonStructure X.C} {b : RibbonStructure Y.C}
    (e : Witt.classOf X = Witt.classOf Y) (ha : PositiveRibbon a) (hb : PositiveRibbon b)
    (m : ℤ) (h : m.natAbs.Coprime (ribbonTwistLevel a * ribbonTwistLevel b)) :
    higherCentralCharge a m = higherCentralCharge b m :=
  Witt.higherCharge_eq_of_class_eq e ha hb m h

#print axioms FusionMultiplicity.Rules.Associativity.symbol_pentagon
#print axioms FusionChannels.Recoupling.pentagon_gauge
#print axioms FusionChannels.associator_pentagon
#print axioms FusionChannels.Recoupling.braided
#print axioms CategoryTheory.BraidedCategory.yang_baxter
#print axioms hopf_handle_value
#print axioms handleMatrix_diagonal
#print axioms handle_label_diagonal
#print axioms handle_vacuum_formula
#print axioms fusionMatrix_handleObject
#print axioms fusionMatrix_surfaceObject
#print axioms surfaceBlock_verlinde
#print axioms closedSurface_verlinde
#print axioms sMatrix_pow_four_over
#print axioms sMatrix_mul_inverseTwist_cube_over
#print axioms exists_ribbonProjectiveRepresentation_over
#print axioms torus_involution_entry
#print axioms torus_involution_trace
#print axioms ribbon_linearLift_trace_eq
#print axioms galois_normalized_weight
#print axioms higherGaussSum_galois
#print axioms higherGaussSum_ne_zero_of_coprime
#print axioms integerGaussSum
#print axioms integerGaussSum_neg
#print axioms higherCentralCharge
#print axioms signedRegularIndicator
#print axioms integerGaussSum_indicator
#print axioms integerGaussSum_center
#print axioms integerGaussSum_galois
#print axioms modularIndicator_galois
#print axioms inverse_power_automorphism
#print axioms integerGaussSum_ne_zero
#print axioms center_integerGaussSum_galois
#print axioms signedRegularIndicator_galois
#print axioms higherCentralCharge_center_mul
#print axioms higherGaussSum_center_coprime
#print axioms higherCentralCharge_center
#print axioms LocalModules.Pointed.translate_branch
#print axioms LocalModules.Pointed.phase_branch
#print axioms LocalModules.Pointed.restrict_sum
#print axioms LocalModules.Pointed.integerGaussSum_pointed
#print axioms LocalModules.Pointed.pointed_dimension
#print axioms Deequivariantization.functionAlgebra_pointed
#print axioms Deequivariantization.higherGaussSum_tannakian

#print axioms LocalModules.local_twist_occurs
#print axioms LocalModules.local_level_dvd
#print axioms LocalModules.galois_vacuum_twist
#print axioms LocalModules.integerGaussSum_restriction
#print axioms LocalModules.higherCharge_restriction

#print axioms Witt.Model.integerGaussSum_normalized
#print axioms Witt.higherCharge_eq_of_class_eq
#print axioms positive_mul_negativeGaussSum
#print axioms surgeryScalar_split
#print axioms surgeryScalar_blowup
