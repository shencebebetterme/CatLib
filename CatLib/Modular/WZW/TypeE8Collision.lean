/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:04:53 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8CollisionSum
public import CatLib.Modular.WZW.TypeE8Vector
public import CatLib.Modular.WZW.TypeE8Steps

/-! # Separation of equal-twist pairs by the E₈ adjoint character

For the two pairs of candidate roots with equal twist the difference of
the probe values factors into powers and cyclotomic factors. The level
bound puts every factor strictly below the order of the phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {k l : ℕ}

theorem position_shift (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 120)
    (h : x.degree = a.degree + eps i) (j : Fin 120) :
    position x.val j = position a.val j + rootPair (eps i) j := by
  have e (n : Fin 8) : (x.val n : ℤ) = (a.val n : ℤ) + eps i n := congrFun h n
  simp only [position,rootPair,e]
  ring

namespace Collision

private theorem scale (q : ℂ) (hq : q ≠ 0) (A n : ℕ) (z : ℤ) (h : (A : ℤ) + z = n) :
    q ^ A * q ^ z = q ^ n := by
  rw [← zpow_natCast,← zpow_add₀ hq,h,zpow_natCast]

private theorem pos (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 4) (r : ℕ)
    (ha : a.val = base i + Pi.single 0 r) (hx : x.degree = a.degree + eps (shift i))
    (j : Fin 120) :
    position x.val j = (exponent i j : ℤ) - 40 + (coeff j : ℤ) * r := by
  rw [position_shift _ _ _ hx,ha,(check_exponent i j).1,(check_coeff j).1]
  simp [position,rootPair]
  ring

theorem value_eq (a : Weight .E₈ k) (x : Weight .E₈ l) (i : Fin 4) (r : ℕ)
    (ha : a.val = base i + Pi.single 0 r) (hx : x.degree = a.degree + eps (shift i)) :
    v k ^ 40 * (v k ^ r)^2 * (∑ j, y k x.val j) = value (v k) (v k ^ r) i := by
  rw [value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp := pos a x i r ha hx j
  rw [y,letter_eq,mul_add,← zpow_neg,← pow_mul,← pow_add,← pow_mul,← pow_mul,
    ← pow_add,← pow_add]
  congr 1 <;> apply scale _ (v_ne_zero _) <;>
    push_cast [Nat.cast_sub (check_coeff j).2,Nat.cast_sub (check_exponent i j).2] <;>
    linarith

private theorem ne (m : ℕ) (hm : 0 < m) (hb : m < k+30) : v k ^ m - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  apply (v_primitive k).pow_ne_one_of_pos_of_lt hm.ne'
  simpa [shiftedLevel,dualCoxeter_E₈]

theorem ne_first (r : ℕ) (h : 2*r + 7 ≤ k) :
    value (v k) (v k ^ r) 0 ≠ value (v k) (v k ^ r) 1 := by
  rw [← sub_ne_zero,first,← pow_mul,← pow_add]
  have h₁ : v k - 1 ≠ 0 := by simpa using (ne (k := k) 1 (by decide) (by omega))
  repeat' apply mul_ne_zero
  all_goals first | exact h₁ | apply ne <;> omega | exact pow_ne_zero _ (v_ne_zero k) |
    exact neg_ne_zero.mpr (pow_ne_zero _ (v_ne_zero k))

theorem ne_second (hk : 2 ≤ k) :
    value (v k) 1 2 ≠ value (v k) 1 3 := by
  rw [← sub_ne_zero,second]
  have h₁ : v k - 1 ≠ 0 := by simpa using (ne (k := k) 1 (by decide) (by omega))
  repeat' apply mul_ne_zero
  all_goals first | exact h₁ | apply ne <;> omega |
    exact neg_ne_zero.mpr (pow_ne_zero _ (v_ne_zero k))

end Collision

open Collision in
theorem vector_collision (hk : 2 ≤ k) (a : Weight .E₈ k) (x x' : Weight .E₈ l)
    (j : Fin 120) (h : x.degree = a.degree + eps 6) (h' : x'.degree = a.degree + eps j)
    (he : (j = 7 ∧ ∃ r, a.val = ![r,1,1,0,0,0,0,0]) ∨
      (j = 9 ∧ a.val = ![1,2,0,0,0,0,0,0])) :
    E₈.probeValue k (adjoint hk).integrableModule x.val ≠
      E₈.probeValue k (adjoint hk).integrableModule x'.val := by
  rw [adjoint_probe,adjoint_probe,ne_eq,add_right_inj]
  intro e
  rcases he with ⟨rfl,r,ha⟩ | ⟨rfl,ha⟩
  · have hb := a.property
    norm_num [level_eq,ha] at hb
    apply ne_first r (k := k) (by omega)
    have h₀ : a.val = base 0 + Pi.single 0 r := by
      rw [ha]
      ext n
      fin_cases n <;> simp [Collision.base]
    rw [← value_eq a x 0 r h₀ h,← value_eq a x' 1 r h₀ h',e]
  · apply ne_second hk
    have h₂ : a.val = base 2 + Pi.single 0 0 := by
      rw [ha,Pi.single_zero,add_zero]
      rfl
    simpa only [pow_zero] using
      ((value_eq a x 2 0 h₂ h).symm.trans ((congrArg (fun z => v k ^ 40 * (v k ^ 0)^2 * z) e).trans
        (value_eq a x' 3 0 h₂ h')))

end CatLib.WZW.TypeE8
