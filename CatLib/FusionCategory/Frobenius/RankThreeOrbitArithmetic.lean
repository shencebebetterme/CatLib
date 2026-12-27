/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:23:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankThreeDivisibility

/-! # Internal endomorphism dimensions for the five rank-three tables

The diagonal of a product of nonnegative matrices dominates the product of
their diagonals. This necessary condition on the multiplicities suffices for
divisibility, without classifying module categories over the five rings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.Perron
open RankThree
set_option maxHeartbeats 1600000

private theorem near (a : ℝ) (ha : 0 < a) (ia : IsIntegral ℤ a)
    (m u v : ℕ) (hm : m ≤ 2) (hu : u^2 ≤ 1 + m*u + v) (hv : v^2 ≤ 1)
    (eq : a*a = 1 + m*a + 1) :
    IsIntegral ℤ ((1 + a^2 + 1)^2 / (1 + a*u + v)) := by
  have hv' : v ≤ 1 := by nlinarith
  have hu' : u ≤ 2 := by nlinarith [Nat.mul_le_mul_right u hm]
  have pos : 0 < 1 + a*u + v := by positivity
  rw [show 1 + a^2 + 1 = 4 + m*a by nlinarith]
  have cert (r s : ℤ) (h : (4 + m*a)^2 = (r + s*a)*(1 + a*u + v)) :
      IsIntegral ℤ ((4 + m*a)^2 / (1 + a*u + v)) := by
    rw [(div_eq_iff pos.ne').mpr h]
    exact (isIntegral_intCast r).add ((isIntegral_intCast s).mul ia)
  interval_cases m
  · have eq' : a*a = 2 := by norm_num at eq; exact eq
    have hu'' : u ≤ 1 := by norm_num at hu; nlinarith
    interval_cases u <;> interval_cases v
    · apply cert 16 0; norm_num
    · apply cert 8 0; norm_num
    · apply cert (-16) 16; norm_num; linear_combination -16 * eq'
    · apply cert 16 (-8); norm_num; linear_combination 8 * eq'
  · have two : a = 2 := by norm_num at eq; nlinarith
    interval_cases u <;> interval_cases v
    · apply cert 36 0; norm_num [two]
    · apply cert 18 0; norm_num [two]
    · apply cert 12 0; norm_num [two]
    · apply cert 9 0; norm_num [two]
    · norm_num at hu
    · apply cert 6 0; norm_num [two]
  · have eq' : a*a = 2 + 2*a := by norm_num at eq; linarith
    interval_cases u <;> interval_cases v
    · apply cert 24 24; norm_num; linear_combination 4 * eq'
    · apply cert 12 12; norm_num; linear_combination 4 * eq'
    · apply cert 24 0; norm_num; linear_combination 4 * eq'
    · apply cert 8 4; norm_num; ring
    · apply cert (-8) 8; norm_num; linear_combination -12 * eq'
    · apply cert 12 0; norm_num; linear_combination 4 * eq'

theorem cubicInverse {K : Type*} [Field K] [CharZero K] (a b : K) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    (u v : ℕ) (hu : u^2 ≤ 1 + u + v) (hv : v^2 ≤ 1 + u)
    (xx : a*a = 1 + a + b) (xy : a*b = a + b) (yy : b*b = 1 + a) :
    IsIntegral ℤ (1 + a*u + b*v)⁻¹ := by
  have vu : v ≤ u + 1 := by nlinarith
  have hu' : u ≤ 2 := by nlinarith
  have hv' : v ≤ 1 := by nlinarith
  have invA : a * (a-b) = 1 := by linear_combination xx - xy
  have invB : b * (1-a+b) = 1 := by linear_combination yy - xy
  have iA := ia.sub ib
  have iB := (isIntegral_one.sub ia).add ib
  have cert (t : K) (it : IsIntegral ℤ t) (eq : (1 + a*u + b*v)*t = 1) :
      IsIntegral ℤ (1 + a*u + b*v)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right eq]
    exact it
  interval_cases u <;> interval_cases v
  · apply cert 1 isIntegral_one; norm_num
  · apply cert _ (((ib.add ib).sub ia).sub isIntegral_one)
    norm_num
    linear_combination 2 * yy - xy
  · apply cert _ (iB.pow 2)
    norm_num
    rw [← yy,← sq,← mul_pow,invB,one_pow]
  · apply cert _ (iA.pow 2)
    norm_num
    rw [← xx,← sq,← mul_pow,invA,one_pow]
  · norm_num at hu
  · apply cert _ (iA.mul (iB.pow 2))
    rw [show (1 + a*(↑(2 : ℕ) : K) + b*(↑(1 : ℕ) : K)) = a * b^2 by
          norm_num; rw [sq b,yy]; linear_combination -xx,
        mul_mul_mul_comm,invA,← mul_pow,invB,one_pow,one_mul]

theorem rankThreeArithmetic (a : Model) (w : Fin 3 → ℝ) (p : Fin 3 → ℕ)
    (pos : ∀ i, 0 < w i) (integ : ∀ i, IsIntegral ℤ (w i))
    (unit : w 0 = 1) (base : p 0 = 1)
    (prod : ∀ i j, w i*w j = ∑ k, (table a i j k : ℝ)*w k)
    (diag : ∀ i, p i ^ 2 ≤ ∑ k, table a i i k * p k) :
    IsIntegral ℤ ((∑ i, w i ^ 2)^2 / ∑ i, w i * p i) := by
  have xx := prod 1 1
  have xy := prod 1 2
  have yy := prod 2 2
  have hu := diag 1
  have hv := diag 2
  simp only [Fin.sum_univ_three,unit,base,Nat.cast_one,one_pow,one_mul]
  have ng (m : ℕ) (hm : m ≤ 2) (eq : table a = selfDualTable 1 0 m 0) :
      IsIntegral ℤ ((1 + w 1 ^ 2 + w 2 ^ 2)^2 / (1 + w 1*p 1 + w 2*p 2)) := by
    simp [eq,selfDualTable,Fin.sum_univ_three,unit,base] at xx xy hu hv
    have y : w 2 = 1 := mul_left_cancel₀ (pos 1).ne' (xy.trans (mul_one _).symm)
    rw [y,one_pow,one_mul]
    rw [y] at xx
    exact near _ (pos 1) (integ 1) m _ _ hm hu (by simpa using hv) xx
  cases a with
  | ising => exact ng 0 (by decide) rfl
  | repS3 => exact ng 1 (by decide) rfl
  | evenE6 => exact ng 2 (by decide) rfl
  | evenSU2Five =>
    simp [table,selfDualTable,Fin.sum_univ_three,unit,base] at xx xy yy hu hv
    rw [div_eq_mul_inv]
    exact (((isIntegral_one.add ((integ 1).pow 2)).add ((integ 2).pow 2)).pow 2).mul
      (cubicInverse _ _ (integ 1) (integ 2) _ _ hu hv xx xy yy)
  | pointed =>
    norm_num [table,pointedTable, FusionTable.ofAdd,Fin.sum_univ_three,unit,base] at xx xy yy hu hv
    have ab : w 1 = w 2 := by nlinarith [pos 1,pos 2]
    have wa : w 1 = 1 := by nlinarith [pos 1]
    have wb := ab.symm.trans wa
    have h : p 1 = p 2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (p 1), Nat.le_self_pow (by decide : 2 ≠ 0) (p 2)]
    have hv' : p 2 ≤ 1 := by nlinarith
    rw [wa,wb,h]
    interval_cases p 2
    · convert (show IsIntegral ℤ ((9 : ℕ) : ℝ) from isIntegral_natCast _) using 1; norm_num
    · convert (show IsIntegral ℤ ((3 : ℕ) : ℝ) from isIntegral_natCast _) using 1; norm_num

end CatLib.Frobenius.Tower.Perron
