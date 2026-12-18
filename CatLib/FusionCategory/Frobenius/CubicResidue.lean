/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:05:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleFrobenius
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # The real seventh cyclotomic cubic in a residue field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.PrimeOrbit
open Polynomial
set_option maxHeartbeats 1500000

def AllowedSeven (l : ℕ) : Prop := l = 7 ∨ l % 7 = 1 ∨ l % 7 = 6

private theorem descend_seven (m a : ℕ) (h : a ^ (2^m) % 7 = 1 ∨ a ^ (2^m) % 7 = 6) :
    a % 7 = 1 ∨ a % 7 = 6 := by
  induction m generalizing a with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',pow_mul] at h
    have s := ih (a^2) h
    rw [Nat.pow_mod] at s
    have lt := Nat.mod_lt a (by decide : 0 < 7)
    generalize a % 7 = b at *
    interval_cases b <;> norm_num at *

/-- A root over a field of dyadic degree forces ramification or splitting at seven. -/
theorem allowedSeven_of_cubic {K : Type*} [Field K] {l : ℕ} [Fact l.Prime] [CharP K l]
    {z : K} (poly : z^3 - z^2 - 2*z + 1 = 0) (m : ℕ)
    (period : z ^ (l ^ (2 ^ m)) = z) : AllowedSeven l := by
  let E := AlgebraicClosure K
  let t := algebraMap K E z
  have cubic : t^3 - t^2 - 2*t + 1 = 0 := by
    simpa only [t,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero]
      using congrArg (algebraMap K E) poly
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (C (1:E) * X^2 + C t * X + C 1)
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  simp [IsRoot] at hu
  have sum : u^6 + u^5 + u^4 + u^3 + u^2 + u + 1 = 0 := by
    linear_combination (u^4-u^3*t+u^3+u^2*t^2-u^2*t-u*t+u+1)*hu - u^3*cubic
  have lp : l.Prime := Fact.out
  by_cases e : u = 1
  · have h : (7 : E) = 0 := by rw [e] at sum; linear_combination sum
    have d : l ∣ 7 := (CharP.cast_eq_zero_iff E l 7).mp (by simpa using h)
    exact .inl ((Nat.prime_dvd_prime_iff_eq lp (by decide)).mp d)
  have u7 : u^7 = 1 := by linear_combination (u-1)*sum
  have nz : u ≠ 0 := by intro eq; simp [eq] at u7
  let hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ord : orderOf u = 7 := orderOf_eq_prime u7 e
  let F := iterateFrobenius E l (2^m)
  have fix : F t = t := by
    change t ^ (l ^ (2^m)) = t
    simpa only [t,map_pow] using congrArg (algebraMap K E) period
  have hf : F u ^ 2 + t * F u + 1 = 0 := by
    simpa only [map_add,map_mul,map_pow,map_one,map_zero,fix] using congrArg F hu
  have sq : F (F u) = u := by
    have rel : (F u - u) * (F u + u + t) = 0 := by linear_combination hf - hu
    rcases mul_eq_zero.mp rel with r|r
    · rw [sub_eq_zero.mp r,sub_eq_zero.mp r]
    have eq : F u = -(u+t) := by linear_combination r
    rw [eq,map_neg,map_add,fix,eq]
    ring
  change (u ^ (l ^ (2^m))) ^ (l ^ (2^m)) = u at sq
  rw [← pow_mul,← pow_add,← mul_two,← pow_succ] at sq
  have pos : 0 < l^(2^(m+1)) := pow_pos lp.pos _
  have dvd : 7 ∣ l^(2^(m+1))-1 := by
    rw [← ord,orderOf_dvd_iff_pow_eq_one]
    apply mul_right_cancel₀ nz
    rw [← pow_succ,Nat.sub_add_cancel pos,sq,one_mul]
  obtain ⟨k,hk⟩ := dvd
  exact .inr (descend_seven (m+1) l (.inl (by omega)))

end CatLib.Frobenius.Tower.PrimeOrbit
