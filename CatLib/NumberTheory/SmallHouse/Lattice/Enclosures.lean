/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:58:57 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Packing

/-! # Certified cosine evaluation by fixed-point angle doubling -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Real

def precision : ℤ := 10^26
def seed (k : ℕ) : ℤ :=
  2*precision - (314159265358979323846*k)^2*precision / (210*2^20*10^20)^2

def iterateCos (k : ℕ) : ℕ → ℤ
  | 0 => seed k
  | n+1 => (iterateCos k n)^2 / precision - 2*precision

def approximate (k : ℕ) := iterateCos k 20

private theorem floor_error (a b : ℤ) (pos : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a:ℝ)/b| ≤ 1 := by
  have h : (b:ℝ) * ((a/b:ℤ):ℝ) + ((a%b:ℤ):ℝ) = a := by
    exact_mod_cast Int.mul_ediv_add_emod a b
  have l : (0:ℝ) ≤ ((a%b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a pos.ne'
  have t : ((a%b:ℤ):ℝ) < b := by exact_mod_cast Int.emod_lt_of_pos a pos
  have p : (0:ℝ) < b := by exact_mod_cast pos
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ p <;>
    linarith [div_mul_cancel₀ (a:ℝ) p.ne']

private def angle (k n : ℕ) : ℝ := (k*π / (210*2^20)) * 2^n
private def error (n : ℕ) : ℝ := (2001*5^n-1)/10^26

private theorem initial (k : ℕ) (hk : k ≤ 210) :
    |(seed k : ℝ)/10^26 - 2*cos (angle k 0)| ≤ error 0 := by
  let x := angle k 0
  let y : ℝ := 314159265358979323846*k / (210*2^20*10^20)
  have top : (k:ℝ) ≤ 210 := by exact_mod_cast hk
  have lo : y ≤ x := by
    unfold y x angle
    linarith [mul_le_mul_of_nonneg_left pi_gt_d20.le (Nat.cast_nonneg (α := ℝ) k)]
  have hi : x ≤ y + 1/10^26 := by
    unfold y x angle
    linarith [mul_le_mul_of_nonneg_left pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) k)]
  have yn : 0 ≤ y := by unfold y; positivity
  have xn := yn.trans lo
  have cap : x ≤ 3/10^6 := by unfold y at hi; linarith
  have sq : |x^2-y^2| ≤ 1/10^26 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ yn lo 2))]
    nlinarith [mul_le_mul (show x-y ≤ 1/10^26 by linarith)
      (show x+y ≤ 1 by linarith) (by linarith) (by positivity)]
  have t := cos_bound (show |x| ≤ 1 by rw [abs_of_nonneg xn]; linarith)
  rw [abs_of_nonneg xn] at t
  have q := pow_le_pow_left₀ xn cap 4
  have a := floor_error ((314159265358979323846*k:ℤ)^2*precision) ((210*2^20*10^20)^2) (by norm_num)
  rw [Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at a
  change |(seed k : ℝ)/10^26 - 2*cos x| ≤ error 0
  rw [seed,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  unfold precision at a ⊢
  push_cast at a ⊢
  unfold y at sq
  rw [abs_le]
  unfold error
  constructor <;> linarith only [abs_le.mp a,abs_le.mp sq,abs_le.mp t,q]


private theorem iterate_bound (k : ℕ) (hk : k ≤ 210) (n : ℕ) (hn : n ≤ 20) :
    |(iterateCos k n:ℝ)/10^26 - 2*cos (angle k n)| ≤ error n := by
  induction n with
  | zero => exact initial k hk
  | succ n ih =>
    have h := ih (by omega)
    let x : ℝ := (iterateCos k n:ℝ) / 10^26
    let y := 2 * cos (angle k n)
    have e : error n ≤ 1 := by
      unfold error
      linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (by omega : n ≤ 20)]
    have a : |x-y| ≤ error n := h
    have b : |y| ≤ 2 := by
      unfold y
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_cos_le_one (angle k n)]
    have c : |x+y| ≤ 5 := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp a,abs_le.mp b,e]
    have sq : |x^2-y^2| ≤ error n * 5 := by
      rw [sq_sub_sq,abs_mul,mul_comm]
      exact mul_le_mul a c (abs_nonneg _) ((abs_nonneg _).trans a)
    have r := floor_error ((iterateCos k n)^2) precision (by unfold precision; norm_num)
    have step : 2*cos (angle k (n+1)) = y^2-2 := by
      rw [show angle k (n+1) = 2 * angle k n by unfold angle; rw [pow_succ]; ring,cos_two_mul]
      unfold y
      ring
    rw [step,iterateCos,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,abs_le]
    unfold precision at r ⊢
    push_cast at r ⊢
    unfold x error at sq
    unfold error
    rw [pow_succ]
    constructor <;> linarith only [abs_le.mp sq,abs_le.mp r]

theorem approx_bound (k : ℕ) (hk : k ≤ 210) :
    |(approximate k:ℝ)/10^26 - 2*cos (k*π/210)| ≤ 2/10^9 := by
  have t := iterate_bound k hk 20 le_rfl
  rw [show angle k 20 = k*π/210 by unfold angle; ring] at t
  exact t.trans (by unfold error; norm_num)

end CatLib.CyclotomicMean.Lattice
