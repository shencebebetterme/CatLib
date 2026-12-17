/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:39:55 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Critical
public import CatLib.Modular.WZW.TypeE7FourTests

/-! # The four critical E₇ rows

Multiply the inverse twist by q²⁴ w² and the character by q³³ w²,
where w = qʳ. The resulting determinant is a polynomial. Its
factorization separates the cyclotomic terms from the central factor
estimated in `TypeE7Critical`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Critical
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

def row : Fin 4 → Fin 28 := ![0,1,11,12]

def exponent : Fin 4 → Fin 28 → ℕ :=
  ![![66,60,58,56,54,52,52,50,48,46,44,38,50,48,46,44,44,42,42,36,40,40,34,38,38,32,36,36],
    ![64,62,58,56,54,52,52,50,48,46,42,40,50,48,46,44,44,40,42,38,38,40,36,36,38,34,34,34],
    ![62,60,58,56,54,52,52,50,48,46,44,42,48,46,44,42,42,40,40,38,38,38,36,36,36,34,34,34],
    ![64,60,58,56,54,52,50,48,46,44,42,38,52,48,46,44,44,42,42,38,40,40,36,38,36,34,36,34]]

theorem exponent_eq : ∀ (i : Fin 4) (j : Fin 28),
    (exponent i j : ℤ) = 33 + position ![0,0,0,0,0,0,1] j + twicePair (eps (row i)) j ∧
    exponent i j ≤ 66 := by decide +kernel

def value (q w : ℂ) (i : Fin 4) : ℂ :=
  ∑ j : Fin 28, if j.val < 12 then w^4 * q^(exponent i j) + q^(66-exponent i j)
    else w^2 * (q^(exponent i j) + q^(66-exponent i j))

def ratio (q w : ℂ) : Fin 4 → ℂ := ![1,q^4,q^24,q^14*w^2]
def inverse (q w : ℂ) : Fin 4 → ℂ := ![q^24*w^2,q^20*w^2,w^2,q^10]

theorem factor (q w : ℂ) :
    (momentMatrix (ratio q w) (inverse q w) (value q w)).det =
    q^12 * (q^2-1) * (q^8-1) * (q^12-1) * (q^20-1) *
      (q^10*w^2-1) * (q^14*w^2-1) * core q w := by
  rw [moment_det]
  norm_num [ratio,inverse,value,core,exponent,Fin.sum_univ_succ]
  ring

theorem det_twelve {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 30) (r : ℕ) (hr : 2*r+1 ≤ k) :
    (momentMatrix (ratio (v k) (v k ^ r)) (inverse (v k) (v k ^ r)) (value (v k) (v k ^ r))).det ≠ 0 := by
  rw [factor, ← pow_mul, ← pow_add _ 10, ← pow_add _ 14]
  have h (m : ℕ) (hl : 0 < m) (hu : m < 2 * (k+18)) : v k ^ m - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    apply (v_primitive k).pow_ne_one_of_pos_of_lt hl.ne'
    rwa [shiftedLevel,show E₇.dualCoxeter = 18 from by decide]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (v_ne_zero k)) (h 2 (by omega) (by omega)))
    (h 8 (by omega) (by omega))) (h 12 (by omega) (by omega))) (h 20 (by omega) (by omega)))
    (h _ (by omega) (by omega))) (h _ (by omega) (by omega))) (core_ne hk hk' r)

end CatLib.WZW.TypeE7.Critical
