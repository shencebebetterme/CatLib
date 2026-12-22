/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:48:46 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeFFields
public import CatLib.Models.WZW.Fields.TypeGException

/-! # The quadratic dimension fields of F₄ at levels one and three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "N" => 2*F₄.shiftedLevel k
local notation "X" => vector hk
open Real

def polynomial (q : ℂ) : ℂ :=
  q^22+q^21+q^20+q^18+q^17+2*q^16+q^15+q^14+q^13+2*q^12+2*q^11+2*q^10+
    q^9+q^8+q^7+2*q^6+q^5+q^4+q^2+q+1

theorem vector_polynomial : ((X).qdim : ℂ) * v k ^ 11 = polynomial (v k) := by
  rw [vector_dimension]
  simp only [Fin.sum_univ_succ,heights,Matrix.cons_val_zero,Matrix.cons_val_succ]
  unfold polynomial
  have nz : v k ≠ 0 := Complex.exp_ne_zero _
  generalize v k = q at *
  field_simp
  ring

theorem half_period : v k ^ F₄.shiftedLevel k = -1 :=
  ((v_primitive k).pow (Nat.mul_pos (by decide) (F₄.shiftedLevel_pos k))
    (mul_comm _ _)).eq_neg_one_of_two_right

theorem vector_one : (vector (k := 1) le_rfl).qdim = qint 5 3 := by
  let q := v 1
  have p : IsPrimitiveRoot q 20 := v_primitive 1
  have neg : q^10 = -1 := half_period
  have h : q^8-q^6+q^4-q^2+1 = 0 := by
    apply mul_left_cancel₀ (show q^2+1 ≠ 0 by
      intro e
      have n : q^2 = -1 := eq_neg_of_add_eq_zero_left e
      apply p.pow_ne_one_of_pos_of_lt (by decide : 4 ≠ 0) (by decide)
      rw [show 4=2*2 from rfl,pow_mul,n]; norm_num)
    linear_combination neg
  have nz : q ≠ 0 := Complex.exp_ne_zero _
  have e : q^4 = zeta 5 := zeta_multiple 4 5 (by decide)
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero 11 nz)
  have d : ((vector (k := 1) le_rfl).qdim : ℂ)*q^11 = polynomial q := vector_polynomial le_rfl
  rw [d,qint_three (by decide),Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_ofNat,← zeta_add_inv,← e]
  have inv : (q^4)⁻¹*q^11 = q^7 := by
    rw [show 11=4+7 from rfl,pow_add,inv_mul_cancel_left₀ (pow_ne_zero _ nz)]
  unfold polynomial
  linear_combination (q^14+q^13+2*q^12+q^11+2*q^10+q^9+3*q^8+q^7+3*q^6+q^5+2*q^4+q^3+
    2*q^2+q+1)*h - inv

theorem vector_three : (vector (k := 3) (by decide)).qdim = 3 + √6 := by
  let q := v 3
  have neg : q^12 = -1 := half_period
  have nz : q ≠ 0 := Complex.exp_ne_zero _
  rw [show (3 : ℝ)+√6 = (2+√6)+1 by ring,← TypeG.level_four_qdim]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_one]
  apply mul_right_cancel₀ (pow_ne_zero 11 nz)
  have d : ((vector (k := 3) (by decide)).qdim : ℂ)*q^11 = polynomial q :=
    vector_polynomial (by decide)
  have g : ((TypeG.vector (k := 4) (by decide)).qdim : ℂ)*q^5 = TypeG.polynomial q :=
    TypeG.vector_polynomial (by decide)
  rw [d]
  unfold TypeG.polynomial at g
  unfold polynomial
  linear_combination (q^10+q^9+q^8+q^6+q^5+q^4+q^2+q+1)*neg - q^6*g

end CatLib.WZW.TypeF
