/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:17:46 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Traces

/-! # Quantum integers and their realization in cyclotomic fields -/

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

def qint (m a : ℕ) := sin (a*π/m) / sin (π/m)

theorem zeta_multiple (a m : ℕ) (ha : 0 < a) :
    zeta (a*m) ^ a = zeta m := by
  rw [zeta,zeta,← Complex.exp_nat_mul,Nat.cast_mul]
  congr 1
  have hn : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [← div_div,← mul_div_assoc,mul_div_cancel₀ _ hn]

theorem sin_difference (m a : ℕ) :
    (2*Complex.I) * (sin (a*π/m) : ℂ) =
      zeta (2*m)^a - (zeta (2*m)^a)⁻¹ := by
  rw [Complex.ofReal_sin,Complex.sin,zeta,← Complex.exp_nat_mul]
  push_cast
  rw [show (a : ℂ)*(2*π*Complex.I/(2*m)) = a*π/m*Complex.I by ring,
    ← Complex.exp_neg]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem qint_eq {m : ℕ} (h : 1 < m) (a : ℕ) :
    (qint m a : ℂ) * (zeta (2*m) ^ a) * (zeta m-1) =
      zeta (2*m) * (zeta m ^ a-1) := by
  let w := zeta (2*m)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have ha : w^a ≠ 0 := pow_ne_zero _ hw
  have pos := sin_pos_of_pos_of_lt_pi (show 0 < π/m by positivity)
    ((div_lt_iff₀ (by positivity : 0 < (m : ℝ))).mpr
      (lt_mul_of_one_lt_right pi_pos (by exact_mod_cast h)))
  have b := sin_difference m 1
  rw [pow_one,Nat.cast_one,one_mul] at b
  have t := sin_difference m a
  have s : w^2 = zeta m := zeta_multiple 2 m (by decide)
  have g : (qint m a : ℂ) * (w - w⁻¹) = w^a - (w^a)⁻¹ := by
    rw [qint,Complex.ofReal_div,← b,← t]
    have ne := Complex.ofReal_ne_zero.mpr pos.ne'
    field_simp
  rw [← s,← pow_mul,mul_comm 2 a,pow_mul]
  change (qint m a : ℂ) * w^a * (w^2-1) = w * ((w^a)^2-1)
  generalize w^a = u at g ha ⊢
  field_simp at g
  linear_combination g

theorem qint_odd {m : ℕ} (h : 1 < m) (a : ℕ) :
    (qint m (2*a+1) : ℂ) * zeta m ^ a * (zeta m - 1) = zeta m ^ (2*a+1)-1 := by
  have e := qint_eq h (2*a+1)
  rw [pow_succ (zeta (2*m)),pow_mul,zeta_multiple 2 m (by decide)] at e
  apply mul_left_cancel₀ (show zeta (2*m) ≠ 0 from Complex.exp_ne_zero _)
  linear_combination e

end CatLib.WZW
