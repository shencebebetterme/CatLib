/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:11:06 +08:00
-/
module

public import CatLib.Models.OddBTwo.Weights

/-! # Weyl dimensions and Casimir twists on the six alcove weights -/

@[expose] public section
noncomputable section
namespace CatLib.OddBTwo
open SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {z : ℂ}

def dim (z : ℂ) : Fin 6 → ℂ :=
  ![1,-1,1,-(z+z⁻¹),z^2+(z^2)⁻¹,z^4+(z^4)⁻¹]

def twist (z : ℂ) : Fin 6 → ℂ :=
  ![1,z^6,z^12,(z^4)⁻¹,z^8,z^2]

theorem dimension_table (h : IsPrimitiveRoot z 18) (i : Fin 6) :
    dimension z (labels i) = dim z i := by
  rw [dimension,div_eq_iff (denominator_ne h),denominator]
  have a : bracket z 5 = bracket z 4 := reflect h 5 4 rfl
  have b : bracket z 6 = bracket z 3 := reflect h 6 3 rfl
  have c : bracket z 7 = bracket z 2 := reflect h 7 2 rfl
  have d : bracket z 8 = bracket z 1 := reflect h 8 1 rfl
  have e : bracket z 10 = -bracket z 1 := periodic h 1
  have f : bracket z 12 = -bracket z 3 := periodic h 3
  have t₁ : bracket z 2 = bracket z 1 * (z+z⁻¹) := by simpa using twice z 1
  have t₂ : bracket z 4 = bracket z 2 * (z^2+(z^2)⁻¹) := twice z 2
  have t₄ : bracket z 1 = bracket z 4 * (z^4+(z^4)⁻¹) := d.symm.trans (twice z 4)
  fin_cases i
  · change denominator z = 1 * _
    rw [one_mul]; rfl
  · change bracket z 7 * bracket z 3 * bracket z 4 * bracket z 10 = -1 * _
    rw [c,e]
    ring
  · change bracket z 5 * bracket z 3 * bracket z 2 * bracket z 8 = 1 * _
    rw [a,d]
    ring
  · change bracket z 7 * bracket z 5 * bracket z 2 * bracket z 12 = -(z+z⁻¹) * _
    rw [c,a,f,t₁]
    ring
  · change bracket z 5 * bracket z 1 * bracket z 4 * bracket z 6 = (z^2+(z^2)⁻¹) * _
    rw [a,b,t₂]
    ring
  change bracket z 7 * bracket z 1 * bracket z 6 * bracket z 8 = (z^4+(z^4)⁻¹) * _
  rw [c,b,d,t₄]
  ring

theorem twist_table (h : IsPrimitiveRoot z 18) (i : Fin 6) :
    z ^ casimir (labels i) = twist z i := by
  fin_cases i
  · exact pow_zero z
  · change z^(18+6) = z^6
    rw [pow_add,h.pow_eq_one,one_mul]
  · rfl
  · change z^(18+14) = (z^4)⁻¹
    rw [pow_add,h.pow_eq_one,one_mul]
    exact inv_eq_of_mul_eq_one_right ((pow_add z 4 14).symm.trans h.pow_eq_one) |>.symm
  · rfl
  change z^(18+2) = z^2
  rw [pow_add,h.pow_eq_one,one_mul]

theorem global (h : IsPrimitiveRoot z 18) : (∑ v, dimension z v ^ 2) = 9 := by
  rw [← Equiv.sum_comp labels]
  simp_rw [dimension_table h]
  have nz := h.ne_zero (by decide)
  have hz := (Green.root h).2.1
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change 1^2 + ((-1:ℂ)^2 + (1^2 + ((-(z+z⁻¹))^2 + ((z^2+(z^2)⁻¹)^2 +
    ((z^4+(z^4)⁻¹)^2 + 0))))) = _
  field_simp
  linear_combination (z^10+z^7+z^6+z^4+z^3+1)*hz

end CatLib.OddBTwo
