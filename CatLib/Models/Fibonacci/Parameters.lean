/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:18:28 +08:00
-/
module

public import CatLib.Models.Fibonacci.YangLee
import CatLib.NumberTheory.PrimitiveAutomorphism

/-! # The four twists of the Fibonacci fusion rule

Every primitive fifth root occurs as the generator twist in a Galois conjugate.
Its dimension is the negative sum of the twist and its inverse.
-/

@[expose] public section
namespace CatLib.Fibonacci
open Label

theorem primitive_twist_tau : IsPrimitiveRoot (twist tau : ℂ) 5 := by
  have h := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_of_coprime 2 (by decide)
  rw [twist_tau, show 4 * (Real.pi : ℂ) * Complex.I / 5 =
      (↑(2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ↑(5 : ℕ)) by push_cast; ring,
    Complex.exp_nat_mul]
  exact h

/-- A given twist can be realized by conjugating all the Fibonacci symbols
with one and the same automorphism of the coefficient field. -/
theorem exists_parameter {t : ℂ} (ht : IsPrimitiveRoot t 5) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (twist tau : ℂ) = t ∧ σ (dimension tau) = -(t + t⁻¹) := by
  obtain ⟨σ,h⟩ := primitive_twist_tau.exists_aut ht
  exact ⟨σ,h,by rw [← neg_eq_iff_eq_neg.mpr twist_add_inv_tau,
    map_neg, map_add, map_inv₀, h]⟩

/-- Choose the Yang–Lee orientation with twist exp(2πi/5). -/
theorem exists_oriented_yangLee :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (Real.sqrt 5 : ℂ) = -(Real.sqrt 5 : ℂ) ∧
      σ (twist tau : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  have p : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 := by
    simpa using Complex.isPrimitiveRoot_exp 5 (by decide)
  obtain ⟨σ,t,d⟩ := exists_parameter p
  refine ⟨σ,?_,t⟩
  rw [yangLee_add_inv,neg_neg,dimension_tau] at d
  push_cast at d
  rw [map_div₀,map_add,map_one,map_ofNat] at d
  linear_combination 2*d

end CatLib.Fibonacci
