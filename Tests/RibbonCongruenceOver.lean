/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:39:06 +08:00
-/
import CatLib.Modular.RibbonIndicator
import CatLib.Modular.LinearLift
import CatLib.FusionCategory.Grading.RotationBound
import CatLib.Modular.FormalCodegree
import CatLib.Modular.PremodularTwistBound
import CatLib.FusionCategory.Center.ProjectiveCongruence

/-! # Compatibility of the projective action with the cyclotomic ribbon data -/

open CategoryTheory CatLib CatLib.FusionCenter Matrix
open scoped Classical MatrixGroups IntermediateField

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
local notation "R" => ribbonProjectiveRepresentationOver k r hm

example : orderOf (R ModularGroup.T) = orderOf (diagonal (twistScalar k r)) :=
  (projectiveTranslationOrder k r hm).trans (orderOf_twistMatrix_over k r).symm

variable [CharZero k]

example : Nat.card {ρ : SL(2, ℤ) →* GL (SimpleClass C) k // ProjGenLinGroup.mk.comp ρ = R} = 12 :=
  card_ribbon_linearLifts k r hm

example (ρ : SL(2, ℤ) →* GL (SimpleClass C) k) (hρ : ProjGenLinGroup.mk.comp ρ = R) :
    let n := orderOf (ρ ModularGroup.T)
    Finite ρ.range ∧ IsOfFinOrder (ρ ModularGroup.T) ∧
      orderOf (R ModularGroup.T) ∣ n ∧ n ∣ 12 * orderOf (R ModularGroup.T) ∧
      (∀ m : ℕ, CongruenceSubgroup.Gamma m ≤ ρ.ker ↔ n ∣ m) ∧
      ∀ ζ : k, IsPrimitiveRoot ζ n → ∀ g i j, ρ g i j ∈ ℚ⟮ζ⟯ := by
  rw [projectiveTranslationOrder]
  exact ⟨(ribbon_linearLift_range k r hm ρ hρ).1,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, ribbon_linearLift_order_pos k r hm ρ hρ, pow_orderOf_eq_one _⟩,
    ribbon_linearLift_level_dvd k r hm ρ hρ, ribbon_linearLift_order_dvd k r hm ρ hρ,
    ribbon_linearLift_gamma_le_ker_iff k r hm ρ hρ,
    fun _ h => ribbon_linearLift_mem_adjoin k r hm ρ hρ h⟩

-- The mass test requires no invertibility hypothesis on the S-matrix.
example (n : ℕ) :
    (∑ i : SimpleClass C, ribbonIndicatorNumerator k r n i * ribbonSimpleDimensionOver k r i) =
      (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) ^ 2 ↔
    diagonal (twistScalar k r) ^ n = 1 := by
  rw [← ribbonTwistLevelOver_dvd_iff_bantay_mass, ← orderOf_twistMatrix_over,
    orderOf_dvd_iff_pow_eq_one]

example (n : ℕ) :
    CongruenceSubgroup.Gamma n ≤ (R).ker ↔
      ∀ i, ribbonIndicatorNumerator k r n i = (∑ j, ribbonSimpleDimensionOver k r j ^ 2) *
        ribbonSimpleDimensionOver k r i :=
  (ribbon_projective_gamma_le_ker_iff_over k r hm n).trans (ribbonTwistLevelOver_dvd_iff_bantay k r n)

example (i j : SimpleClass C) :
    r.sMatrix k i j ∈ indicatorValueField k (orderOf (R ModularGroup.T)) := by
  rw [projectiveTranslationOrder]
  exact sMatrix_mem_levelField k r hm i j

example (n : ℕ) (ht : ∀ i, twistScalar k r i ^ n = 1) :
    CongruenceSubgroup.Gamma n ≤ (R).ker :=
  (ribbon_projective_gamma_le_ker_iff_twists k r hm n).mpr ht

example : Nat.card (R).range ≤ Nat.card SL(2, ZMod (ribbonTwistLevelOver k r)) :=
  (ribbon_projective_range_finite_over k r hm).2.2

example (z : k) (hz : z ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
    (i : SimpleClass C) : IsIntegral ℤ (z ^ 5 / (orderOf (twistScalar k r i) : k)) :=
  ((andersonMooreVafa_twists k r hz).2 i).2

example : ∃ (n : ℕ) (ζ : k), 0 < n ∧ IsPrimitiveRoot ζ n ∧
    positiveGaussSum k r ∈ ℚ⟮ζ⟯ ∧ negativeGaussSum k r ∈ ℚ⟮ζ⟯ := by
  obtain ⟨n,ζ,h,hζ,_,_,_,hp,hm⟩ := ribbonData_cyclotomic k r
  exact ⟨n,ζ,h,hζ,hp,hm⟩
end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)

example : ribbonProjectiveRepresentation r hm = ribbonProjectiveRepresentationOver ℂ r hm := rfl

example : rotationExponent ℂ r.toBraidingTwist.toPivotal =
    (orderOf (ribbonProjectiveRepresentation r hm ModularGroup.T) : ENat) := by
  rw [rotationExponent_eq_orderOf_twists r hm, orderOf_twistMatrix]
  exact congrArg Nat.cast (projectiveTranslationOrder ℂ r hm).symm

example (z : ℂ) (h : z ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimension r i ^ 2) :
    let A := z⁻¹ • r.sMatrix ℂ
    A * Aᴴ = 1 := (normalized_modular_unitary r hm h).1
end

#print axioms card_ribbon_linearLifts
#print axioms ribbon_linearLift_gamma_le_ker_iff
#print axioms ribbon_linearLift_mem_adjoin
#print axioms ribbon_linearLift_model
#print axioms ribbon_projective_gamma_le_ker_iff_twists
#print axioms exists_ribbon_projective_congruence_over
#print axioms ribbonData_cyclotomic
#print axioms exists_cyclotomic_projective_representation
#print axioms gaussSum_ratio_torsion
#print axioms normalized_modular_unitary
