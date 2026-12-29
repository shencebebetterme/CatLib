/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:42:52 +08:00
-/
module

public import CatLib.Models.SlTwo.Table
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

/-!
# Recovering the order of the bracket parameter

A character nonzero on every simple object satisfies the path recurrence
for multiplication by weight one. Writing its first entry as `q + q⁻¹`,
the recurrence gives quantum integers, and the first vanishing one occurs
at `k+2`. This determines the order of `q²` for every such character.
-/

@[expose] public section
namespace CatLib.SlTwo

variable {k : ℕ}

/-- Multiplying by the fundamental object moves one step along the alcove. -/
theorem fundamental_rule (hk : 1 ≤ k) (i j : Weight k) :
    table k ⟨1,by omega⟩ i j =
      (if j.val + 1 = i.val then 1 else 0) + (if i.val + 1 = j.val then 1 else 0) := by
  simp only [table,fusion,fusionCoeff,Nat.even_iff]
  split_ifs <;> omega

/-- Extend a function on the alcove to the upper wall by zero. -/
def wallValue {K : Type*} [Zero K] (d : Weight k → K) (n : ℕ) :=
  if h : n ≤ k then d ⟨n, by omega⟩ else 0

@[simp] theorem wallValue_apply {K : Type*} [Zero K] (d : Weight k → K) (i : Weight k) :
    wallValue d i.val = d i := by
  simp [wallValue, Nat.le_of_lt_succ i.isLt]

theorem weight_sum_at {K : Type*} [AddCommMonoid K] (d : Weight k → K) (n : ℕ) :
    (∑ j : Weight k, if n = j.val then d j else 0) = wallValue d n := by
  unfold wallValue
  split
  · rename_i h
    let i : Weight k := ⟨n,by omega⟩
    simpa only [Fin.ext_iff,i] using
      (Finset.sum_ite_eq Finset.univ i d).trans (ite_eq_left (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- The dimension character evaluated on the row with one factor of
weight one, including the last row of the alcove. -/
theorem fundamental_sum {K : Type*} [Semiring K] (d : Weight k → K) (hk : 1 ≤ k)
    (n : ℕ) (hn : n < k) :
    (∑ j : Weight k, (table k ⟨1,by omega⟩ ⟨n+1,by omega⟩ j : K) * d j) =
      wallValue d n + wallValue d (n+2) := by
  simp only [fundamental_rule hk,Nat.cast_add,apply_ite (Nat.cast : ℕ → K),
    Nat.cast_one,Nat.cast_zero,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Nat.succ.injEq]
  rw [← weight_sum_at, ← weight_sum_at]
  simp only [eq_comm]

/-- Quantum integers from the two-step recurrence, including its final boundary value. -/
theorem dimension_geom_sum {K : Type*} [Field K] {d : ℕ → K} {q : K}
    (hq : q ≠ 0) (h₀ : d 0 = 1) (h₁ : d 1 = q + q⁻¹)
    (rec : ∀ n < k, d 1 * d (n+1) = d n + d (n+2)) (n : ℕ) (hn : n ≤ k+1) :
    q ^ n * d n = ∑ j ∈ Finset.range (n+1), (q ^ 2) ^ j := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one =>
    rw [h₁,pow_one,Finset.sum_range_succ]
    simp [mul_add,sq,hq,add_comm]
  | more n ih ih' =>
    have e := rec n (by omega)
    rw [h₁] at e
    have he : q ^ (n + 1) * d (n + 1) = q ^ n * d n + (q ^ 2) ^ (n + 1) := by
      rw [ih (by omega),ih' (by omega),Finset.sum_range_succ (n := n+1)]
    rw [Finset.sum_range_succ,← ih' (by omega)]
    rw [show d (n+2) = (q + q⁻¹) * d (n+1) - d n by linear_combination -e]
    rw [pow_succ (q ^ 2) (n+1),show (q ^ 2) ^ (n+1) =
      q ^ (n+1) * d (n+1) - q ^ n * d n by rw [he]; ring]
    rw [pow_succ q (n+1),pow_succ q n]
    field_simp
    ring

theorem order_of_fundamental {K : Type*} [Field K] [CharZero K] (hk : 1 ≤ k)
    (d : Weight k → K) (h₀ : d 0 = 1) (hn : ∀ i, d i ≠ 0)
    (mul : ∀ i, d ⟨1,by omega⟩ * d i = ∑ j, (table k ⟨1,by omega⟩ i j : K) * d j)
    {q : K} (hq : q ≠ 0) (h₁ : d ⟨1,by omega⟩ = q + q⁻¹) :
    IsPrimitiveRoot (q ^ 2) (k+2) := by
  have step (n : ℕ) (h : n < k) :
      wallValue d 1 * wallValue d (n+1) = wallValue d n + wallValue d (n+2) := by
    rw [← fundamental_sum d hk n h,← mul]
    simp [wallValue,hk,h]
  have formula := dimension_geom_sum (d := wallValue d) hq
    (by simpa [wallValue] using h₀) (by simpa [wallValue,hk] using h₁) step
  have zero : (∑ j ∈ Finset.range (k+2), (q ^ 2) ^ j) = 0 := by
    rw [← formula (k+1) le_rfl]
    simp [wallValue]
  have ne : q ^ 2 ≠ 1 := by
    intro e
    simp [e] at zero
    have : k + 2 = 0 := by exact_mod_cast zero
    omega
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) ?_ ?_
  · apply sub_eq_zero.mp
    rw [← geom_sum_mul,zero,zero_mul]
  · rintro (_|n) _ h e
    · omega
    have eq := geom_sum_mul (q ^ 2) (n+1)
    rw [e,sub_self,← formula n (by omega)] at eq
    have hd : wallValue d n ≠ 0 := by
      rw [wallValue,dite_eq_left (by omega)]
      exact hn _
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) hd) (sub_ne_zero.mpr ne) eq

end CatLib.SlTwo
