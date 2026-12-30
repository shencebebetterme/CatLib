/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:18:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedWeights
public import CatLib.FusionCategory.Dimension.WeightIntegrality
public import CatLib.FusionRing.Grading.PrimePower

/-! # Divisibility by the lost degrees

A regular weight is an algebraic integer, even before summing over
degrees. Consequently the index of a dominant tensor functor is an
algebraic integer multiple of the order of the degree kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]

namespace FusionGrading
variable (γ : FusionGrading k C G)
    {D : Type*} [Category* D] [FusionCategory k D] (F : C ⥤ D)

theorem homWeight_isIntegral (g : G) (Y : D) :
    IsIntegral ℤ (γ.homWeight F g Y) := by
  exact weightedRegularHom_isIntegral k F (fun i => if γ.degree i = g then 1 else 0)
    (fun i => by split; exact isIntegral_one; exact isIntegral_zero) Y

variable [F.Additive] [F.Monoidal]
local notation "T" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "H" => degreeKernel γ (T)
local notation "I" => fusionGlobalFPDim (C := C) k / fusionGlobalFPDim (C := D) k

theorem index_div_degreeKernel_isIntegral (dom : IsDominant F) :
    IsIntegral ℤ ((I) / Nat.card (H)) := by
  let := γ.degreeKernel_finite (T)
  rw [γ.index_eq_card_mul F dom,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact γ.homWeight_isIntegral F 1 (𝟙_ D)

/-- Integral multiples of powers of the index detect powers of the
order of the degree kernel. -/
theorem degreeKernel_pow_dvd (dom : IsDominant F)
    {m n : ℕ} {a : ℝ} (ha : IsIntegral ℤ a) (eq : (I) ^ m * a = n) :
    Nat.card (H) ^ m ∣ n := by
  let := γ.degreeKernel_finite (T)
  apply dvd_of_integral_natCast_div (K := ℝ) (pow_ne_zero _ Nat.card_pos.ne')
  rw [← eq,Nat.cast_pow,mul_div_right_comm,← div_pow]
  exact ((γ.index_div_degreeKernel_isIntegral F dom).pow _).mul ha

theorem degreeKernel_dvd (dom : IsDominant F) {n : ℕ} (eq : (I) = n) :
    Nat.card (H) ∣ n := by
  let := γ.degreeKernel_finite (T)
  apply dvd_of_integral_natCast_div (K := ℝ) Nat.card_pos.ne'
  rw [← eq]
  exact γ.index_div_degreeKernel_isIntegral F dom

end FusionGrading

end CatLib
