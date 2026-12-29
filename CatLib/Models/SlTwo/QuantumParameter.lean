/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:36:57 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumAlcove
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # The fundamental quantum integer at the standard parameter -/

@[expose] public section
namespace CatLib.QuantumSL2.Weyl

/-- At the standard choice of the root, the fundamental character is the
positive eigenvalue of the level-ℓ path graph. -/
theorem quantumInteger_two {ℓ : ℕ} {q : ℂˣ}
    (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2))) :
    quantumInteger ℂ q 2 = ((2 * Real.cos (Real.pi / ((ℓ+2 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have e := QuantumGroup.quantumInteger_add q 1 1
  rw [integer_one q (not_self_inverse h)] at e
  have t : quantumInteger ℂ q 2 = (q : ℂ)⁻¹ + q := by
    simpa [QuantumGroup.weight] using e
  rw [t,hq,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos]
  push_cast
  rw [neg_mul,Complex.exp_neg,div_mul_eq_mul_div]
  ring

end CatLib.QuantumSL2.Weyl
