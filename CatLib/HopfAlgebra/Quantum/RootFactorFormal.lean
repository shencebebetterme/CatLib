/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:20:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorFormalStep
public import CatLib.HopfAlgebra.Quantum.RootFactorFormalSeries

/-! # Coefficientwise intertwining for arbitrary divided powers

This is an equality of finite sums in the generic tensor square. Each
summand is written in divided powers and Laurent coefficients so that it
admits a lift to the integral tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open TensorProduct Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i : ι)
local notation "G" => generic D
local notation "V" => U (generic D)
local notation "R" => U (generic D) ⊗[Frac] U (generic D)
local notation "q₀" => Datum.param (generic D) i

theorem genericDelta_normalized (s : Half) (r t : ℕ) :
    genericDelta D i s r t = weight q₀ (-(r : ℤ) * t) •
      (normalizedPower q₀ (weightedSlot D i s) r *
        normalizedPower q₀ (fixedSlot D i s) t) := by
  cases s <;> simp only [genericDelta, normalizedPower, weightedSlot, fixedSlot, divided,
    root, Algebra.TensorProduct.tmul_pow, one_pow, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, tmul_smul, ← smul_tmul']
  all_goals rw [smul_comm (_⁻¹) (_⁻¹)]

theorem genericTwist_normalized (s : Half) (r t : ℕ) :
    genericTwist D i s r t = weight q₀ (-(r : ℤ) * t) •
      (normalizedPower q₀ (fixedSlot D i s) t *
        normalizedPower q₀ (twistedSlot D i s) r) := by
  cases s <;> simp only [genericTwist, normalizedPower, twistedSlot, fixedSlot, divided,
    root, Algebra.TensorProduct.tmul_pow, one_pow, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, tmul_smul, ← smul_tmul']
  all_goals rw [smul_comm (_⁻¹) (_⁻¹)]

@[simp] theorem genericTerm_zero : genericTerm D i 0 = 1 := by
  rw [genericTerm, WeightModule.RootSeries.coefficient_zero, one_smul, divided_zero, divided_zero]
  rfl

/-- For each simple root and each sign, the formal root factor intertwines the
ordinary and twisted coproducts of every divided power, coefficient by coefficient. -/
theorem generic_intertwining (s : Half) (a n : ℕ) :
    ∑ r ∈ range (min a n + 1), genericTerm D i (n-r) * genericDelta D i s r (a-r) =
    ∑ r ∈ range (min a n + 1), genericTwist D i s r (a-r) * genericTerm D i (n-r) := by
  simp only [genericDelta_normalized, genericTwist_normalized]
  exact plane_intertwining q₀ (factorial_ne_zero (D.pos i)) _ _ _ _ (genericTerm_zero D i)
    (weighted_plane D i s) (twisted_plane D i s) (generic_step D i s) a n

end CatLib.QuantumGroup.Lusztig.RootFactor
