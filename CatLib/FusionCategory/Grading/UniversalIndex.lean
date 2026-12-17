/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:34:03 +08:00
-/
module

public import CatLib.FusionRing.Grading.PrimePower
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.TensorCategory.Semisimple.Grading

/-! # Divisibility of an integral multiple of the global FP dimension

If the `m`-th power of the global FP dimension divides a natural number
in the ring of algebraic integers, so does the `m`-th power of the order
of any faithful grading. This applies to the universal grading even when
the category is not weakly integral. -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace BasedRingData
variable {ι A G : Type*} [Ring A] [Fintype ι] [Group G] (B : BasedRingData ι A)
    (γ : B.toPositiveBasis.Grading G)

/-- The dimension of the neutral component is an algebraic integer. -/
theorem neutralFPDim_integral (unit : B.IsUnital) :
    IsIntegral ℤ (B.componentFPDim γ 1) := by
  apply IsIntegral.sum
  intro i _
  split
  · exact (B.fpDim_integral unit (B.isTransitive_of_unital unit) _).pow 2
  · exact isIntegral_zero

/-- The order of a faithful grading divides the global FP dimension as an
algebraic integer. Divisibility of rational integers follows by cancellation. -/
theorem card_pow_dvd_of_integral_multiple (unit : B.IsUnital) (hf : γ.IsFaithful)
    {m n : ℕ} {a : ℝ} (ha : IsIntegral ℤ a) (eq : B.globalFPDim ^ m * a = n) :
    Nat.card G ^ m ∣ n := by
  let := Finite.of_surjective _ hf
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  apply dvd_of_integral_natCast_div (pow_ne_zero _ Fintype.card_ne_zero) (K := ℝ)
  rw [← eq, B.globalFPDim_eq_card_mul_neutral γ unit hf, Nat.cast_pow, mul_pow, mul_assoc,
    mul_div_cancel_left₀ _ (by positivity)]
  exact ((B.neutralFPDim_integral γ unit).pow m).mul ha

end BasedRingData

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

/-- Use the universal degrees for the composition basis as a faithful grading
of the finite fusion basis. Both relations express containment of a simple. -/
def compositionGrading [Fintype (SimpleClass C)] :
    FusionGrading k C (semisimpleUniversalGradingGroup k C) where
  degree := (semisimpleUniversalGrading k C).degree
  mul_degree i j l h := (semisimpleUniversalGrading k C).mul_degree i j l
    ((composition_coeff_ne_zero_iff k (IsMultifusionCategory.semisimple k) i j l).mpr
      ((fusion_coeff_ne_zero_iff k i j l).mp h))

/-- The prime divisors of the universal grading group are controlled by
integral multiples of powers of the global FP dimension. -/
theorem universalCard_pow_dvd_of_integral_multiple {m n : ℕ} {a : ℝ}
    (ha : IsIntegral ℤ a) (eq : fusionGlobalFPDim (C := C) k ^ m * a = n) :
    Nat.card (semisimpleUniversalGradingGroup k C) ^ m ∣ n := by
  let := SimpleClass.fintype k C
  rw [fusionGlobalFPDim_eq_basedRing] at eq
  exact (fusionBasedRingData (C := C) k).card_pow_dvd_of_integral_multiple
    (compositionGrading k C) (fusionBasedRingData_isFusion k).2
    (semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k)) ha eq

end CatLib
