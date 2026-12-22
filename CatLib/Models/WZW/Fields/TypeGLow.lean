/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:40:21 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeGFields
public import CatLib.Models.WZW.Fields.TypeE6Low

/-! # Quadratic dimension fields in type G₂ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 3*G₂.shiftedLevel k
local notation "X" => vector hk

def polynomial (q : ℂ) := q^10+q^9+q^6+q^5+q^4+q+1

theorem vector_polynomial : ((X).qdim : ℂ) * v k ^ 5 = polynomial (v k) := by
  rw [vector_sum,polynomial]
  have h := v_ne_zero k
  field_simp
  ring

theorem root15 {q : ℂ} (p : IsPrimitiveRoot q 15) :
    (2*polynomial q - q^5)^2 = 5*q^10 := by
  have aux : q^8-q^7+q^5-q^4+q^3-q+1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero
      (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide : 5 ≠ 0) (by decide)))
      (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide))))
    linear_combination (q-1)*p.pow_eq_one
  unfold polynomial
  linear_combination 4*(q^12+3*q^11+4*q^10+3*q^9+3*q^8+4*q^7+5*q^6+4*q^5+3*q^4+3*q^3+
    4*q^2+3*q+1)*aux

theorem root21 {q : ℂ} (p : IsPrimitiveRoot q 21) :
    (2*polynomial q - 3*q^5)^2 = 21*q^10 := by
  have aux : q^12-q^11+q^9-q^8+q^6-q^4+q^3-q+1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero
      (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide : 7 ≠ 0) (by decide)))
      (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide))))
    linear_combination (q-1)*p.pow_eq_one
  unfold polynomial
  linear_combination 4*(q^8+3*q^7+4*q^6+3*q^5+3*q^4+3*q^3+4*q^2+3*q+1)*aux

theorem root24 {q : ℂ} (p : IsPrimitiveRoot q 24) :
    (polynomial q - 2*q^5)^2 = 6*q^10 := by
  have aux : q^8-q^4+1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero
      (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide : 12 ≠ 0) (by decide)))
      (show q^4+1 ≠ 0 by
        intro e
        have h : q^4 = -1 := eq_neg_of_add_eq_zero_left e
        apply p.pow_ne_one_of_pos_of_lt (by decide : 8 ≠ 0) (by decide)
        rw [show 8 = 4*2 by rfl,pow_mul,h]; norm_num))
    linear_combination p.pow_eq_one
  unfold polynomial
  linear_combination (q^12+2*q^11+q^10+3*q^8+2*q^7+q^6+2*q^5+3*q^4+q^2+2*q+1)*aux

theorem level_one_square : (2*(vector (k := 1) le_rfl).qdim - 1)^2 = 5 := by
  have e := root15 (q := v 1) (v_primitive 1)
  rw [← vector_polynomial (k := 1) le_rfl,← mul_assoc,← sub_one_mul,mul_pow,← pow_mul] at e
  have h := mul_right_cancel₀ (pow_ne_zero 10 (v_ne_zero 1)) e
  exact_mod_cast h

theorem level_three_square : (2*(vector (k := 3) (by decide)).qdim - 3)^2 = 21 := by
  have e := root21 (q := v 3) (v_primitive 3)
  rw [← vector_polynomial (k := 3) (by decide),← mul_assoc,← sub_mul,mul_pow,← pow_mul] at e
  have h := mul_right_cancel₀ (pow_ne_zero 10 (v_ne_zero 3)) e
  exact_mod_cast h

theorem level_four_square : ((vector (k := 4) (by decide)).qdim - 2)^2 = 6 := by
  have e := root24 (q := v 4) (v_primitive 4)
  rw [← vector_polynomial (k := 4) (by decide),← sub_mul,mul_pow,← pow_mul] at e
  have h := mul_right_cancel₀ (pow_ne_zero 10 (v_ne_zero 4)) e
  exact_mod_cast h

theorem sqrt_field {z : ℝ} (hz : 0 < z) (a b c : ℕ) (ha : 0 < a) (hc : b*b < c)
    (h : (a*z-b)^2 = (c : ℝ)) : ℚ⟮(z : ℂ)⟯ = ℚ⟮(√(c : ℝ) : ℂ)⟯ := by
  have pos : 0 ≤ a*z-b := by
    have p : (b : ℝ)*b < c := by exact_mod_cast hc
    have t : 0 < (a : ℝ)*z := by positivity
    nlinarith [show 0 < ((a : ℝ)*z)^2 by positivity]
  have eq : (√(c : ℝ) : ℂ) = (a : ℂ)*z-b := by
    rw [← h,Real.sqrt_sq pos]
    push_cast
    rfl
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · have d : (z : ℂ) = ((√(c : ℝ) : ℂ)+b)/a := by
      rw [eq,sub_add_cancel,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ha.ne')]
    exact (show ((√(c : ℝ) : ℂ)+b)/a ∈ ℚ⟮(√(c : ℝ) : ℂ)⟯ from
      IntermediateField.div_mem _ (add_mem (mem_adjoin_simple_self ℚ _) (IntermediateField.natCast_mem _ _))
        (IntermediateField.natCast_mem _ _)) |> fun x => d.symm ▸ x
  rw [eq]
  exact sub_mem (mul_mem (IntermediateField.natCast_mem _ _) (mem_adjoin_simple_self ℚ _)) (IntermediateField.natCast_mem _ _)

end CatLib.WZW.TypeG
