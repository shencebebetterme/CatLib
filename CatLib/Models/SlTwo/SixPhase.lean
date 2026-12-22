/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:29:44 +08:00
-/
module

public import CatLib.Models.SlTwo.IsingGenerator

/-! # The central charge at level six -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Transitive Fermionic Complex
open scoped Classical ComplexConjugate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem qdim_rev (k : ℕ) (j : Weight k) : qdim k j.rev = qdim k j := by
  rw [qdim_def,sMatrix_symm,sMatrix_reflect,sMatrix_symm,qdim_def]
  simp

namespace Six

theorem t2 : twist 6 2 = I := by
  refine Eq.trans ?_ exp_pi_div_two_mul_I
  rw [twist]
  congr 1
  norm_num
  ring

theorem t4 : twist 6 4 = -I := by
  rw [← neg_one_mul I,← t2,← exp_pi_mul_I, twist, twist, ← exp_add]
  congr 1
  norm_num
  ring

theorem t6 : twist 6 6 = -1 := by
  rw [show (-1:ℂ) = (-1)^3 by norm_num,← exp_pi_mul_I, twist, ← exp_nat_mul]
  congr 1
  norm_num
  ring

theorem t5 : twist 6 5 = twist 6 1 := by
  rw [← one_mul (twist 6 1),← exp_two_pi_mul_I, twist, twist, ← exp_add]
  congr 1
  norm_num
  ring

theorem spin : twist 6 1 * twist 6 3 = Ising.ζ ^ 9 := by
  rw [twist,twist,Ising.ζ,← exp_add,← exp_nat_mul]
  congr 1
  norm_num
  ring

theorem odd_dim : (qdim 6 3 : ℂ)^2 = 2 * (qdim 6 1 : ℂ)^2 := by
  rw [qdim_eq_div_sin, qdim_eq_div_sin]
  suffices qdim 6 3 ^ 2 = 2 * qdim 6 1 ^ 2 by
    rw [← qdim_eq_div_sin,← qdim_eq_div_sin]
    exact_mod_cast this
  rw [qdim_eq_div_sin,qdim_eq_div_sin]
  norm_num
  rw [show Real.pi * 4 / 8 = Real.pi / 2 by ring,show Real.pi * 2 / 8 = Real.pi / 4 by ring,
    Real.sin_pi_div_two,Real.sin_pi_div_four]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [div_pow,h]
  ring

local notation "R₆" => RibbonCategory.ribbon (C:=SU2 6)
variable [Fintype (SimpleClass (SU2 6))]

theorem gauss : ribbonGaussSum (R₆) =
    (twist 6 1 + twist 6 3) * (qdim 6 3 : ℂ)^2 := by
  rw [standard_gauss]
  change (∑ i : Fin 7, twist 6 i * (qdim 6 i : ℂ)^2) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change twist 6 0 * (qdim 6 0 : ℂ)^2 + (twist 6 1 * (qdim 6 1 : ℂ)^2 +
    (twist 6 2 * (qdim 6 2 : ℂ)^2 + (twist 6 3 * (qdim 6 3 : ℂ)^2 +
    (twist 6 4 * (qdim 6 4 : ℂ)^2 + (twist 6 5 * (qdim 6 5 : ℂ)^2 +
    twist 6 6 * (qdim 6 6 : ℂ)^2))))) = _
  rw [show qdim 6 6 = _ from qdim_rev 6 0,show qdim 6 5 = _ from qdim_rev 6 1,
    show qdim 6 4 = _ from qdim_rev 6 2,twist_zero,t2,t4,t5,t6,odd_dim]
  ring

theorem charge : multiplicativeCentralCharge (R₆) ^ 2 = Ising.ζ ^ 9 := by
  have e : ribbonGaussSum (R₆) = Ising.ζ ^ 9 * conj (ribbonGaussSum (R₆)) := by
    rw [gauss,← spin,map_mul,map_pow,conj_ofReal,map_add,← inv_eq_conj (norm_twist 6 1),
      ← inv_eq_conj (norm_twist 6 3)]
    have n : twist 6 1 ≠ 0 := exp_ne_zero _
    have m : twist 6 3 ≠ 0 := exp_ne_zero _
    field_simp
    ring
  have h := gaussSum_ne_zero (R₆) (data 6).modular
  rw [multiplicativeCentralCharge,div_pow,div_eq_iff (by simpa using h),
    ← ofReal_pow,← normSq_eq_norm_sq,normSq_eq_conj_mul_self,sq,← mul_assoc,← e]

end Six
end CatLib.SlTwo.SU2
