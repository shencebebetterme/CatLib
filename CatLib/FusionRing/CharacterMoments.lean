/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:40:04 +08:00
-/
module

public import CatLib.FusionRing.CharacterColumns

/-! # Spectral concentration of fusion coefficients

In a complete character table the squared norm of each normalized column is
one. Splitting off any character bounds all the other entries and the error
in the contribution of that character to the unit coefficient of a power.
At power three this is the estimate used in (5.5) of Dong–Palcoux–Plessis.
-/

@[expose] public section
noncomputable section

namespace CatLib.BasedRingData

open scoped Classical BigOperators
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A]
    (B : BasedRingData I A) (χ : I → A →+* ℂ)
    (distinct : Function.Injective χ)
    (dual : ∀ a i, χ a (B.basis (B.dual i)) = star (χ a (B.basis i)))
    (e : I) (one : B.basis e = 1)
local notation "codeg" => fun a : I => ∑ k, ‖χ a (B.basis k)‖^2

include distinct dual one

/-- Removing a distinguished character leaves exactly the residual mass of
the normalized column, even for complex-valued characters. -/
theorem character_column_residual (j b : I) :
    ∑ a ∈ Finset.univ.erase b, ‖χ a (B.basis j)‖^2 / codeg a =
      1 - ‖χ b (B.basis j)‖^2 / codeg b := by
  have col := B.character_column_orthogonality χ distinct dual e one j j
  simp only [ite_true] at col
  have mass : ∑ a, ‖χ a (B.basis j)‖^2 / codeg a = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.star_def,Complex.conj_mul'] using col
  rw [←mass]
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ b))

/-- Each remaining character value is bounded by its codegree times the
residual column mass after removing the chosen character. -/
theorem character_norm_sq_le_residual (j a b : I) (ne : a ≠ b) :
    ‖χ a (B.basis j)‖^2 ≤ codeg a * (1 - ‖χ b (B.basis j)‖^2 / codeg b) := by
  have pos (c : I) : 0 < codeg c := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨e,Finset.mem_univ _,by simp [one]⟩
  rw [mul_comm,←div_le_iff₀ (pos a),←B.character_column_residual χ distinct dual e one j b]
  exact Finset.single_le_sum (f:=fun c => ‖χ c (B.basis j)‖^2 / codeg c)
    (fun c _ => div_nonneg (sq_nonneg _) (pos c).le) (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)

/-- If the other characters have modulus at most M on a basis element X,
their contribution to the unit coefficient of X^(n+2) is bounded by M^n
times their remaining column mass. This includes the cubic estimate with n=1. -/
theorem unitCoeff_power_error_le (j b : I) (n : ℕ) (M : ℝ)
    (bound : ∀ a ≠ b, ‖χ a (B.basis j)‖ ≤ M) :
    ‖(B.basis.repr ((B.basis j)^(n+2)) e : ℂ) - χ b (B.basis j)^(n+2) / (codeg b : ℂ)‖ ≤
      M^n * (1 - ‖χ b (B.basis j)‖^2 / codeg b) := by
  let x := B.basis j
  let summand (a : I) := χ a x ^ (n+2) / (codeg a : ℂ)
  have expansion := B.basisCoeff_eq_character_sum χ distinct dual e one e (x^(n+2))
  simp only [one,map_one,star_one,one_mul,map_pow] at expansion
  have residual := B.character_column_residual χ distinct dual e one j b
  change ‖(B.basis.repr (x^(n+2)) e : ℂ) - summand b‖ ≤ _
  rw [expansion,←residual,Finset.mul_sum]
  change ‖∑ a, summand a - _‖ ≤ _
  rw [←Finset.sum_erase_add Finset.univ summand (Finset.mem_univ b),add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  have pos : 0 ≤ codeg a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have small := pow_le_pow_left₀ (norm_nonneg _) (bound a (Finset.ne_of_mem_erase ha)) n
  change ‖χ a x ^ (n+2) / (codeg a : ℂ)‖ ≤ _
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,pow_add,mul_div_assoc]
  exact
    mul_le_mul_of_nonneg_right small (div_nonneg (sq_nonneg ‖χ a x‖) pos)

end CatLib.BasedRingData
