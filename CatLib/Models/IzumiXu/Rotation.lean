/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 09:13:14 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols

/-! # Cubic phases of Izumi–Xu recoupling coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu

theorem omega_ne_one : omega ≠ 1 := by
  intro e
  have h := omega_square
  norm_num [e] at h

namespace Diagonal

theorem cube : omega ^ 3 = 1 := by
  linear_combination (omega-1) * omega_square

theorem pow_mod (n : ℕ) : omega ^ (n%3) = omega ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3,pow_add,pow_mul,cube,one_pow,mul_one]

end Diagonal

namespace Coeff
variable (s : Branch)

theorem value_phase (x : R) : value s (phase x) = value s x * omega := by
  have neg (a : L) : realPart s (-a) = -realPart s a := by
    simpa [realPart,ground] using realPart_sub s 0 a
  simp only [value,phase,neg,realPart_sub]
  linear_combination -realPart s x.2 * omega_square

theorem value_rot (n : ℕ) (x : R) : value s (rot n x) = value s x * omega ^ n := by
  rw [← Diagonal.pow_mod n, rot]
  have : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 3 <;> simp [value_phase,pow_two,mul_assoc]

end Coeff
end CatLib.IzumiXu
