/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:25:23 +08:00
-/
module

public import CatLib.Models.WZW.Fields.QuantumSum

/-! # Reflections, translations and differences of quantum integers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k
open Real
variable {m : ℕ}

theorem qint_pos_denom (hm : 1 < m) : 0 < sin (π/m) :=
  sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity : 0 < (m : ℝ))).mpr
    (lt_mul_of_one_lt_right pi_pos (by exact_mod_cast hm)))

theorem qint_one (hm : 1 < m) : qint m 1 = 1 := by
  rw [qint,Nat.cast_one,one_mul,div_self (qint_pos_denom hm).ne']

theorem qint_reflect (hm : 1 < m) {a b : ℕ} (h : a+b=m) :
    qint m a = qint m b := by
  have p : (m : ℝ) ≠ 0 := by positivity
  have e : (a : ℝ) = m-b := eq_sub_of_add_eq (by exact_mod_cast h)
  rw [qint,qint,e,sub_mul,sub_div,mul_comm (m : ℝ),mul_div_cancel_right₀ _ p,sin_pi_sub]

theorem qint_shift (hm : 1 < m) {a b : ℕ} (h : a=m+b) :
    qint m a = -qint m b := by
  have p : (m : ℝ) ≠ 0 := by positivity
  rw [h,qint,qint,Nat.cast_add,add_mul,add_div,mul_comm (m : ℝ),mul_div_cancel_right₀ _ p,
    add_comm π,sin_add_pi,neg_div]

theorem qint_difference (hm : 1 < m) (a : ℕ) :
    qint m (a+2) - qint m a = 2 * cos ((a+1 : ℝ) * π/m) := by
  rw [qint,qint,← sub_div,div_eq_iff (qint_pos_denom hm).ne',Nat.cast_add,Nat.cast_ofNat]
  let r := ((a : ℝ)+1)*π/m
  rw [show ((a : ℝ)+2)*π/m = r + π/m by dsimp [r]; ring,
    show (a : ℝ)*π/m = r - π/m by dsimp [r]; ring,sin_add,sin_sub]
  dsimp [r]
  ring

theorem qint_three (hm : 1 < m) :
    qint m 3 = 1+2*cos (2*π/m) := by
  have h := qint_difference hm 1
  rw [qint_one hm,Nat.cast_one,one_add_one_eq_two] at h
  exact eq_add_of_sub_eq' h

end CatLib.WZW
