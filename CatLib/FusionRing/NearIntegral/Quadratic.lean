/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:44:03 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers

/-! # Comparing ordinary and signed near-integral dimensions

If an automorphism moves both exceptional dimensions, compare the norms
of the two global dimensions. The integral dimension quotient and the
coefficient bounds force equality of norms and traces.
-/

@[expose] public section
namespace CatLib.NearIntegral
variable {M N a b m : ℤ} {x u : ℂ} (σ : ℂ ≃ₐ[ℚ] ℂ)

private theorem quadratic_pair (M : ℤ) (hx : x ^ 2 = (a : ℂ) * x + b) (mx : σ x ≠ x) :
    ((M : ℂ) + x ^ 2) * σ ((M : ℂ) + x ^ 2) =
      (((M + b) ^ 2 + M * a ^ 2 : ℤ) : ℂ) ∧
    ((M : ℂ) + x ^ 2) + σ ((M : ℂ) + x ^ 2) =
      ((2 * (M + b) + a ^ 2 : ℤ) : ℂ) := by
  have hσ := congrArg σ hx
  simp only [map_pow, map_add, map_mul, map_intCast] at hσ
  have zero : (σ x - x) * (σ x + x - a) = 0 := by linear_combination hσ - hx
  have moved : σ x = a - x := by
    linear_combination (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr mx)
  rw [map_add, map_intCast, map_pow, moved]
  push_cast
  constructor
  · linear_combination (x ^ 2 - a * x + 2 * M + b) * hx
  · linear_combination 2 * hx

private theorem norm_le_of_integral {H G : ℤ} (p : 0 < G) (nn : 0 ≤ H) (nz : H ≠ 0)
    (q : IsIntegral ℤ ((H : ℂ) / G)) : G ≤ H := by
  obtain ⟨z,e⟩ := integer_of_fixed_complex q (by intro τ; simp)
  have prod : z * G = H := by
    exact_mod_cast (eq_div_iff (by exact_mod_cast p.ne' : (G : ℂ) ≠ 0)).mp e
  exact Int.le_of_dvd (lt_of_le_of_ne nn nz.symm) ⟨z, by rw [← prod, mul_comm]⟩

/-- The common quadratic field forces the intrinsic dimension and the
Perron dimension to be conjugate. M counts squared signed dimensions
on the complementary subring and b is the signed constant term. -/
theorem conjugate_of_quadratic
    (pos : 0 < N) (nonneg : 0 ≤ M) (mass : M ≤ N) (const : |b| ≤ N) (coef : |a| ≤ m)
    (hx : x ^ 2 = (a : ℂ) * x + b) (hu : u ^ 2 = (m : ℂ) * u + N)
    (mx : σ x ≠ x) (mu : σ u ≠ u) (nz : (M : ℂ) + x ^ 2 ≠ 0)
    (q : IsIntegral ℤ (((M : ℂ) + x ^ 2) / (N + u ^ 2))) :
    (M : ℂ) + x ^ 2 = N + u ^ 2 ∨ σ ((M : ℂ) + x ^ 2) = N + u ^ 2 := by
  obtain ⟨pn,tn⟩ := quadratic_pair σ M hx mx
  obtain ⟨pd,td⟩ := quadratic_pair σ N hu mu
  have q' := q.map σ.toRingHom.toIntAlgHom
  change IsIntegral ℤ (σ _) at q'
  have norm := q.mul q'
  rw [map_div₀, div_mul_div_comm, pn, pd] at norm
  have ne : (M+b)^2 + M*a^2 ≠ 0 := by
    intro e
    rw [e, Int.cast_zero] at pn
    exact mul_ne_zero nz ((map_ne_zero σ).mpr nz) pn
  have lower := norm_le_of_integral (by positivity) (by positivity) ne norm
  have sq : a^2 ≤ m^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg a) coef 2
  have ab := abs_le.mp const
  have v : M*a^2 ≤ N*m^2 := mul_le_mul mass sq (sq_nonneg _) pos.le
  have w : (M+b)^2 ≤ (N+N)^2 := by nlinarith
  have em : M = N := by nlinarith
  have eb : b = N := by nlinarith
  subst M b
  have ea : a^2 = m^2 := mul_left_cancel₀ pos.ne' (by linarith)
  rw [ea] at tn pn
  have e : ((N : ℂ) + x ^ 2 - (N + u ^ 2)) *
      (σ ((N : ℂ) + x ^ 2) - (N + u ^ 2)) = 0 := by
    linear_combination pn - pd - ((N : ℂ) + u ^ 2) * (tn - td)
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

end CatLib.NearIntegral
