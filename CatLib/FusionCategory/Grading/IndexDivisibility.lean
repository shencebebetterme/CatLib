/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:32:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.EtaleDegreeIndex
public import CatLib.FusionCategory.Grading.InducedDivisibility

/-! # Divisibility by the degree support of a connected étale algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]

namespace IsConnectedEtaleAlgebraObject
variable [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)

theorem fpDim_div_degreeSupport_isIntegral :
    IsIntegral ℤ (fusionFPDim k A / Nat.card (ha.degreeSupport γ)) := by
  let := ha.degreeSupport_finite γ
  rw [ha.fpDim_eq_card_mul_neutral γ,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact fusionFPDim_isIntegral k _

theorem degreeSupport_dvd {n : ℕ} (eq : fusionFPDim k A = n) :
    Nat.card (ha.degreeSupport γ) ∣ n := by
  let := ha.degreeSupport_finite γ
  apply dvd_of_integral_natCast_div (K := ℝ) Nat.card_pos.ne'
  rw [← eq]
  exact ha.fpDim_div_degreeSupport_isIntegral γ

end IsConnectedEtaleAlgebraObject
end CatLib
