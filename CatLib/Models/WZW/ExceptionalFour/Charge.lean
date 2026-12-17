/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:45:32 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Dimensions
public import CatLib.Models.WZW.ExceptionalFour.Phases
public import CatLib.Models.Ising.Witt

/-! # The Gauss sum and positive central charge of G₂ at level four

After grouping equal phases, the two factors in the nonconstant part of
the Gauss sum contribute the square roots of two and three. Their product
is the same square root of six that occurs in the dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Row := ℕ × ℕ × ℕ
private def row (i : Label) : Row := (exponent i % 48,dimPair i)
private def rows : List Row :=
  [(0,1,0),(12,10,4),(28,40,16),(0,49,20),(24,15,6),
   (24,15,6),(42,60,24),(16,40,16),(12,10,4)]

private theorem table : (Finset.univ : Finset Label).val.map row = (rows : Multiset Row) := by
  decide +kernel

private def term (a : Row) : ℂ := q ^ a.1 * (pairVal a.2 : ℂ)

private theorem summands : ∑ i : Label, i.twist * (dim i : ℂ)^2 = (rows.map term).sum := by
  have eq (i : Label) : i.twist * (dim i : ℂ)^2 = term (row i) := by
    rw [twist_pow, ← Complex.ofReal_pow, dim_sq,qmod]
    rfl
  simp_rw [eq]
  change (((Finset.univ : Finset Label).val.map (term ∘ row)).sum) = _
  rw [← Multiset.map_map, table, Multiset.map_coe, Multiset.sum_coe]

theorem q_three : q ^ 3 = Ising.ζ := by
  rw [q,Ising.ζ, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem q_fortytwo : q ^ 42 = (Ising.ζ ^ 2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← q_three, ← pow_mul, ← pow_add]
  exact q_prim.pow_eq_one

private theorem phase₂ : 1 + q ^ 12 = Real.sqrt 2 * q ^ 6 := by
  rw [← Ising.dimension_spin,Ising.spin_root,← q_three, ← pow_mul, ← pow_mul]
  linear_combination q24

private theorem phase₃ : 1 + 2*q^16 = Real.sqrt 3 * q^12 := by
  have a : q ^ 12 = Complex.I := by
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    rw [q, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have b : q ^ 16 = Complex.exp (((Real.pi - Real.pi/3 : ℝ) : ℂ) * Complex.I) := by
    rw [q, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [a,b,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
  push_cast
  ring

private theorem phases : (1 + q^12) * (1 + 2*q^16) = -y * q^42 := by
  have h : (y : ℂ) = Real.sqrt 2 * (Real.sqrt 3 : ℂ) := by
    rw [y, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [phase₂, phase₃, h]
  linear_combination (Real.sqrt 2 : ℂ) * Real.sqrt 3 * q^18 * q24

private theorem sum_table : (rows.map term).sum =
    (20 + 8*y) * ((1 + q^12) * (1 + 2*q^16) + 3*q^42) := by
  norm_num [rows,term,pairVal,q24]
  ring

theorem S_gauss [Fintype (SimpleClass S)] :
    ribbonGaussSum R = (Ising.ζ ^ 2)⁻¹ * (12 + 4*y) := by
  have eq : ribbonGaussSum R = ∑ i : Label, i.twist * (dim i : ℂ)^2 := by
    rw [ribbonGaussSum, ← Equiv.sum_comp labels]
    exact Finset.sum_congr rfl fun i _ => by
      rw [S_positive,(quantumModel .G₂ 4).twistScalar_eq]
      rfl
  rw [eq,summands,sum_table,phases,q_fortytwo]
  have hy : (y : ℂ)^2 = 6 := by exact_mod_cast y_sq
  linear_combination -8 * (Ising.ζ ^ 2)⁻¹ * hy

theorem S_charge [Fintype (SimpleClass S)] :
    multiplicativeCentralCharge R = (Ising.ζ ^ 2)⁻¹ := by
  have pos : 0 < 12 + 4*y := by have := y_pos; positivity
  rw [multiplicativeCentralCharge,S_gauss]
  have h : (12:ℂ) + 4*y = ((12 + 4*y : ℝ) : ℂ) := by push_cast; rfl
  rw [h,norm_mul,norm_inv,norm_pow,Ising.ζ_primitive.norm'_eq_one (by decide),one_pow,
    inv_one,one_mul,Complex.norm_real,Real.norm_of_nonneg pos.le,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr pos.ne')]

end CatLib.WZW.ExceptionalFour
