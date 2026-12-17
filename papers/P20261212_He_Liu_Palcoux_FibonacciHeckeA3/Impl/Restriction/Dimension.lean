/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Transport
/-! # Positive simple dimensions from the restriction matrix -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
local notation "R" => ribbonCenterOfSpherical ℂ h.p h.spherical
local notation "u" => fusionUnitClass (C := C) ℂ

/-- Evaluating the restriction matrix against the first S column gives the
Frobenius–Perron dimensions of the underlying simples. -/
theorem restricted_dim (i : SimpleClass C) :
    ∑ j, scaledS j 0 * (coeff (h.e j) i : ℝ) = 60 * fusionFPDim ℂ i.rep := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  have pos : PositiveRibbon R := h.positive
  have dim (j : Fin 29) :
      scaledS j 0 = fusionFPDim ℂ (h.e j).rep * scaledS 0 0 := by
    have d := h.first j
    rw [pos, Complex.ofReal_inj] at d
    exact ((eq_div_iff (first_positive 0).ne').mp d).symm
  have aux (a : SimpleClass C) :
      ∑ j, scaledS j 0 * (coeff (h.e j) a : ℝ) =
        fusionGlobalFPDim (C := C) ℂ * scaledS 0 0 * fusionFPDim ℂ a.rep := by
    rw [mul_right_comm, ← fpDim_centralInductionObj, fpDim_center_underlying,
      fusionFPDim_sum_simples, ← h.e.sum_comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [induction_coeff, dim]
    ring
  have z := s_fixed h.p h.spherical R (centerBraidingTwist_induced h.p) (h.e 0)
  rw [← h.e.sum_comp, show vacuum (h.e 0) = 1 from h.fixed.unit] at z
  have symm (j : Fin 29) :
      centerNormalizedS h.p R (h.e 0) (h.e j) = (scaledS j 0 : ℂ) / 60 := by
    refine Eq.trans ?_ (h.entry j 0)
    exact congrArg (· / _) (sMatrix_swap R (h.e 0) (h.e j))
  simp_rw [symm, div_mul_eq_mul_div, ← Finset.sum_div] at z
  have unit : ∑ j, scaledS j 0 * (coeff (h.e j) u : ℝ) = 60 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [div_eq_iff (by norm_num : (60 : ℂ) ≠ 0), Nat.cast_one, one_mul] at z
    exact z
  rw [aux, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit, mul_one] at unit
  rw [aux, unit]

end CatLib.MoritaClassification.HeckeCenter
