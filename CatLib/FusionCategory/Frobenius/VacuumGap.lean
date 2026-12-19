/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:07:23 +08:00
-/
module

public import CatLib.NumberTheory.RankNorm
public import CatLib.NumberTheory.TotalPositivityQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A gap for small totally positive algebraic integers

The cubic applied to the translated quadratic sends the closed interval
from zero to 31/10 strictly inside the unit disk.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open Finset IntermediateField
open scoped IntermediateField Classical

private theorem small_integer_zero {z : ℂ} (hz : IsIntegral ℤ z)
    (small : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ‖σ z‖ < 1) : z = 0 := by
  let E := ℚ⟮z⟯
  let t : E := ⟨z,mem_adjoin_simple_self _ _⟩
  let : FiniteDimensional ℚ E := adjoin.finiteDimensional (hz.tower_top (A := ℚ))
  by_contra nz
  have ne : t ≠ 0 := fun e => nz (congrArg Subtype.val e)
  have hit : IsIntegral ℤ t := (isIntegral_algebraMap_iff (B := ℂ)).mp hz
  have le := one_le_abs_fieldNorm ne hit
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ,norm_prod] at le
  have lt (j : E →ₐ[ℚ] ℂ) : ‖j t‖ < 1 := by
    obtain ⟨σ,ext⟩ := extend_complex_embedding E j
    rw [← ext]
    exact small σ
  rw [← mul_prod_erase _ _ (mem_univ E.val)] at le
  have rest : (∏ j ∈ univ.erase E.val, ‖j t‖) ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (lt j).le)
  exact (lt E.val).not_ge (le.trans (mul_le_of_le_one_right (norm_nonneg _) rest))

private theorem cubic_bound (w : ℝ) (h : |w| ≤ 131/100) : |w * (w^2 - 1)| < 1 := by
  rw [abs_mul,← sq_abs]
  have nn := abs_nonneg w
  rcases lt_trichotomy |w| 1 with lo|eq|hi
  · rw [abs_of_nonpos (by nlinarith : |w| ^ 2 - 1 ≤ 0)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right nn (by nlinarith)) lo
  · norm_num [eq]
  rw [abs_of_nonneg (by nlinarith : 0 ≤ |w| ^ 2 - 1)]
  exact lt_of_le_of_lt (mul_le_mul h (by nlinarith : |w| ^ 2 - 1 ≤ (131/100 : ℝ)^2 - 1)
    (by nlinarith) (by norm_num)) (by norm_num)

theorem golden_of_small_moved {z : ℂ} (hz : IsIntegral ℤ z) (pos : IsTotallyPositiveAlgebraic z)
    (small : ∀ τ : ℂ ≃ₐ[ℚ] ℂ, ‖τ z‖ ≤ 31/10)
    {σ : ℂ ≃ₐ[ℚ] ℂ} (mv : σ z ≠ z) : z ^ 2 - 3*z + 1 = 0 := by
  let w := z ^ 2 - 3*z + 1
  have three : IsIntegral ℤ (3 : ℂ) := by
    simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 3)
  have iw : IsIntegral ℤ w := ((hz.pow 2).sub (three.mul hz)).add isIntegral_one
  have zero : w * (w^2 - 1) = 0 := by
    apply small_integer_zero (iw.mul ((iw.pow 2).sub isIntegral_one))
    intro τ
    obtain ⟨r,hr,e⟩ : ∃ r : ℝ, 0 < r ∧ τ z = (r : ℂ) :=
      pos.choose_spec (τ.toAlgHom.comp (algebraicClosure ℚ ℂ).val)
    have le := small τ
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at le
    have hw : τ w = ((r^2 - 3*r + 1 : ℝ) : ℂ) := by norm_num [w,e,map_ofNat]
    rw [map_mul,map_sub,map_pow,map_one,hw,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
    apply cubic_bound
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r-3/2)]
  rcases mul_eq_zero.mp zero with done|e
  · exact done
  exfalso
  apply mv
  have h : z * (z-1) * (z-2) * (z-3) = 0 := by
    convert e using 1
    dsimp [w]
    ring
  simp only [mul_eq_zero,sub_eq_zero] at h
  rcases h with ((h|h)|h)|h <;> norm_num [h,map_ofNat]

end CatLib.Frobenius.Tower.OrbitDegree
