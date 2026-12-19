/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:04:39 +08:00
-/
module

public import CatLib.Modular.Transitive.Even
public import CatLib.NumberTheory.CodegreeNorm

/-! # Cyclotomic normalization for the even SU(2) labels -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar SlTwo Polynomial
open scoped Classical
set_option maxHeartbeats 1150000
variable {k p : ℕ}
set_option backward.isDefEq.respectTransparency false

def phase (k : ℕ) : ℂ := Complex.exp (-Real.pi * Complex.I / (k+2:ℂ))

theorem phase_conjugate (kp : k+2 = p) (pr : Nat.Prime p) (big : 5 ≤ p)
    (ψ : AddChar (ZMod p) ℂ) (prim : IsPrimitiveRoot (ψ 1) p) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (phase k ^ 2) = (ψ 2)^2 := by
  have a : IsPrimitiveRoot (phase k ^ 2) p := by
    have b : phase k ^ 2 = (Complex.exp (2*Real.pi*Complex.I/p))⁻¹ := by
      rw [phase,← Complex.exp_nat_mul,← Complex.exp_neg,← kp]
      push_cast
      congr 1
      ring
    rw [b]
    exact (Complex.isPrimitiveRoot_exp _ pr.ne_zero).inv
  have b : IsPrimitiveRoot (ψ 2 ^ 2) p := by
    have e : ψ 2 ^ 2 = ψ 1 ^ 4 := by
      rw [← map_nsmul_eq_pow,← map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul]
      norm_num
    rw [e]
    exact prim.pow_of_coprime _ (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide) big)).symm
  exact exists_complex_lift_of_minpoly_root (a.isIntegral pr.pos)
    (by rw [← cyclotomic_eq_minpoly a pr.pos,cyclotomic_eq_minpoly b pr.pos]; exact minpoly.aeval ..)

theorem phase_sin (k n : ℕ) :
    (Real.sin (Real.pi * n / (k+2:ℝ)) : ℂ) =
      (phase k ^ n - (phase k ^ n)⁻¹) * Complex.I / 2 := by
  rw [Complex.ofReal_sin,Complex.sin,phase,← Complex.exp_nat_mul,← Complex.exp_neg]
  push_cast
  congr 4 <;> ring

theorem phase_qdim (k : ℕ) (i : Fin (k/2+1)) :
    (qdim k (evenWeight k i) : ℂ) =
      (phase k ^ (2*i.val+1) - (phase k ^ (2*i.val+1))⁻¹) / (phase k - (phase k)⁻¹) := by
  rw [qdim_eq_div_sin,Complex.ofReal_div]
  have a := phase_sin k (2*i.val+1)
  have b := phase_sin k 1
  simp only [Nat.cast_one,mul_one,pow_one] at b
  rw [Nat.cast_add,Nat.cast_one] at a
  change (Real.sin (Real.pi * ((↑(2*i.val : ℕ):ℝ)+1) / (k+2:ℝ)) : ℂ) / _ = _
  rw [a,b,div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),
    mul_div_mul_right _ _ Complex.I_ne_zero]

variable {ψ : AddChar (ZMod p) ℂ} {σ : ℂ ≃ₐ[ℚ] ℂ}

theorem phase_dimension (eq : σ (phase k ^ 2) = (ψ 2)^2) (i : Fin (k/2+1)) :
    σ (qdim k (evenWeight k i) : ℂ) = sine ψ (index p k i) / sine ψ 1 := by
  have a : ψ (2*index p k i) = ψ 2 ^ (2*i.val+1) := by
    rw [← map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]
    simp [index,evenWeight]
  rw [phase_qdim,map_div₀,map_sub,map_sub,map_inv₀,map_inv₀,map_pow,
    sine,sine,map_neg_eq_inv,map_neg_eq_inv,a,mul_one]
  rw [map_pow] at eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · rw [e]
  rw [e,Odd.neg_pow (show Odd (2*i.val+1) from ⟨i.val,rfl⟩),inv_neg,inv_neg,
    neg_sub_neg,neg_sub_neg]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

theorem phase_twist (eq : σ (phase k ^ 2) = (ψ 2)^2) (i : Fin (k/2+1)) :
    σ (twist k (evenWeight k i)) = ψ (1 - index p k i ^ 2) := by
  have a : twist k (evenWeight k i) = ((phase k ^ 2) ^ (i.val*(i.val+1)))⁻¹ := by
    rw [twist,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_neg]
    simp only [evenWeight,Function.Embedding.coeFn_mk]
    push_cast
    congr 1
    rw [← div_div]
    ring
  rw [a,map_inv₀,map_pow,eq,← map_nsmul_eq_pow,← map_nsmul_eq_pow,← map_neg_eq_inv]
  simp only [index,evenWeight,Function.Embedding.coeFn_mk,nsmul_eq_mul]
  push_cast
  congr 1
  ring

end CatLib.Transitive
