/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:31:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairArithmetic

/-! # Square divisors from the denominator of a normalized link -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron

theorem square_denominator {q : ℚ} {n : ℕ} (np : 0 < n)
    (qp : 0 < (q : ℝ)) (hi : IsIntegral ℤ (((n : ℝ) * (q : ℝ)^2 : ℝ) : ℂ)) :
    ∃ d : ℕ, d^2 ∣ n ∧ 1 ≤ d*(q : ℝ) := by
  have dp := q.den_pos
  have num : (0 : ℝ) < q.num := by
    rw [Rat.cast_def] at qp
    rwa [div_pos_iff_of_pos_right (by positivity)] at qp
  have npos : 0 < q.num := by exact_mod_cast num
  have val : (q : ℝ) = q.num.natAbs / (q.den : ℝ) := by
    rw [Rat.cast_def,← Int.cast_natCast q.num.natAbs,Int.natCast_natAbs,abs_of_pos npos]
  obtain ⟨m,_,eq⟩ := integral_nat (a := (n : ℝ) * (q : ℝ)^2) (by positivity)
    ⟨(n : ℚ)*q^2,by simp⟩ hi
  rw [val,div_pow,← mul_div_assoc,div_eq_iff (by positivity)] at eq
  have h : n*q.num.natAbs^2 = m*q.den^2 := by exact_mod_cast eq
  refine ⟨q.den,((q.reduced.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    (by rw [h]; exact dvd_mul_left _ _),?_⟩
  rw [Rat.cast_def,mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast (show 1 ≤ q.num by omega)

theorem link_denominator {ρ : ℝ} (pos : 0 < ρ) (rat : ∃ q : ℚ, ρ = q)
    {n : ℕ} (np : 0 < n)
    {r l : ℕ} (lo : 0 < (r : ℝ) - ρ*l)
    (hi : IsIntegral ℤ (((n : ℝ) * (((r : ℝ) - ρ*l) / (ρ*r+l))^2 : ℝ) : ℂ)) :
    ∃ d : ℕ, d^2 ∣ n ∧ ρ ≤ d := by
  obtain ⟨u,rfl⟩ := rat
  let q := ((r : ℚ)-u*l)/(u*r+l)
  have hr : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) (sub_pos.mp lo)
  have val : (q : ℝ) = ((r : ℝ)-u*l)/(u*r+l) := by simp [q]
  rw [← val] at hi
  obtain ⟨d,dv,le⟩ := square_denominator np (by rw [val]; exact div_pos lo (by positivity)) hi
  rw [val,← mul_div_assoc,le_div_iff₀ (by positivity)] at le
  refine ⟨d,dv,?_⟩
  apply (mul_le_mul_iff_left₀ hr).mp
  nlinarith [show 0 ≤ (d : ℝ)*u*l by positivity]

end CatLib.Frobenius.Tower.Perron
