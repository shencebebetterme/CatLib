/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:00:59 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Corner

/-! # The fusion selection rule from a level-one coweight -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Corner
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "P" => t.rootPairing ℝ
local notation "H" => t.dualCoxeter
local notation "I" => Fin t.rank
variable (a : Weight t 1)

def value (b : Weight t k) := t.centralPhase a.vector b.degree

theorem norm_value (b : Weight t k) : ‖value a b‖ = 1 := by
  rw [value,centralPhase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem value_ne (b : Weight t k) : value a b ≠ 0 := Complex.exp_ne_zero _

theorem at_vacuum : value a (O) = 1 := by
  have u : (O).degree = 0 := by ext i; simp [Weight.degree,Weight.vacuum]
  have v := t.lattice_add 0 0
  rw [add_zero,left_eq_add] at v
  rw [value,centralPhase,u,v]
  simp

theorem symmetric (b : Weight t k) :
    value a b = t.centralPhase b.vector a.degree := by
  unfold value centralPhase
  rw [t.levelForm.symmetric.eq]
  rfl

variable {a} (h : Integral a)
include h

theorem selection {x y z : Weight t k} (m : mult x y z ≠ 0) :
    value a z = value a x * value a y := by
  let w (i : Weight t k) : ℝ := mult x y i * i.qdim
  let p := value a x * value a y
  have n : p ≠ 0 := mul_ne_zero (value_ne _ _) (value_ne _ _)
  have unit (i : Weight t k) : ‖value a i / p‖ = 1 := by simp [p,norm_value]
  have e : ∑ i, (w i : ℂ) * (value a i / p) = ∑ i, (w i : ℂ) := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div,div_eq_iff n]
    have l := congrFun (t.verlinde_mul k x y) (along a k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      characterBasis_apply,character h] at l
    simp only [w,Complex.ofReal_mul,Complex.ofReal_natCast,mult_cast,verlinde_qdim]
    unfold p value
    simp_rw [mul_assoc,mul_comm (↑(Weight.qdim _) : ℂ) (t.centralPhase _ _)]
    rw [l]
    ring
  have le (i : Weight t k) (_ : i ∈ univ) :
      w i * (value a i / p).re ≤ w i :=
    mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) i.qdim_pos.le)
      ((Complex.re_le_norm _).trans_eq (unit i))
  have re := congrArg Complex.re e
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at re
  have maximal := (sum_eq_sum_iff_of_le le).mp re z (mem_univ _)
  have pos : 0 < w z := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero m) z.qdim_pos
  have eq := mul_left_cancel₀ pos.ne' (maximal.trans (mul_one (w z)).symm)
  have sq := Complex.norm_sub_one_sq_eq_of_norm_eq_one (unit z)
  rw [eq,sub_self,mul_zero] at sq
  exact (div_eq_one_iff_eq n).mp (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq)))

theorem neutral {x y : Weight t k} (m : mult x y y ≠ 0) : value a x = 1 :=
  mul_right_cancel₀ (value_ne _ _) ((selection h m).symm.trans (one_mul _).symm)

end CatLib.WZW.Corner
