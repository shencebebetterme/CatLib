/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:14:42 +08:00
-/
module

public import CatLib.Models.Fibonacci.Dimension
public import CatLib.FusionCategory.Frobenius.GeneratorSquareField
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.Frobenius.Reduction

/-! # A fixed nonintegral factor with intrinsic quotient five -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
open Fibonacci
local notation "F" => Fibonacci.Category
local notation "φ" => (fusionFPDim ℂ tauLine : ℂ)

def tauSelfDual : tauLine ≅ tauLineᘁ :=
  rightDualIso (recoupling.linePairing Label.tau rfl (F_vacuum_ne_zero Label.tau))
    HasRightDual.exact

theorem tau_nonintegral {n : ℕ} (pos : 0 < n) (m : ℕ) :
    (n : ℂ) * φ ^ 2 ≠ m := by
  intro eq
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (φ^2) = φ^2 := by
    apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 by exact_mod_cast pos.ne')
    rw [eq]
    simpa only [map_mul,map_natCast] using congrArg σ eq
  obtain ⟨z,hz⟩ := integer_of_fixed_complex
    (((isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).mpr
      (fusionFPDim_isIntegral ℂ tauLine)).pow 2) fixed
  change (z : ℂ) = φ ^ 2 at hz
  have poly : φ ^ 2 = 1 + φ := by exact_mod_cast tau_square
  have e : (z : ℂ)^2 - 3 * z + 1 = 0 := by
    rw [hz]
    linear_combination (φ^2 + φ - 1) * poly
  have ze : z^2 - 3*z + 1 = 0 := by exact_mod_cast e
  have split : z ≤ 0 ∨ z = 1 ∨ z = 2 ∨ 3 ≤ z := by omega
  rcases split with h|h|h|h <;> nlinarith

theorem tau_factor (s : ∀ i : SimpleClass F, i.rep ≅ (doubleDual F).obj i.rep) :
    categoricalDimOfIso ℂ s ^ 2 = 5 * φ^2 := by
  obtain ⟨u,h⟩ := Fibonacci.pseudoUnitary
  rw [categoricalDimOfIso_independent ℂ s u,h,Fibonacci.global_dimension]
  push_cast
  have poly : φ ^ 2 = 1 + φ := by exact_mod_cast tau_square
  linear_combination -4 * poly

end CatLib.Frobenius.DeligneExchange
