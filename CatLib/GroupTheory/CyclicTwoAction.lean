/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:58:07 +08:00
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Commuting operators with a unique involution

Suppose that whenever two operators have nontrivial involutory
actions, their product acts trivially. Then for any commuting pair,
after taking a common odd power, one action is a power of the other.
This is the cyclicity of the 2-part in the form needed for a scalar
commutator, without constructing any quotient of the operator group.
-/

public section
namespace CatLib

open Subgroup

variable {E : Type*} [Group E] {D C : Subgroup E}
    (unique : ∀ a ∈ D, ∀ b ∈ D, a ^ 2 ∈ C → b ^ 2 ∈ C → a ∉ C → b ∉ C → a * b ∈ C)

include unique

/-- Reduce the order of the first operator by matching its last
nontrivial power with the involution from the second operator. -/
private theorem cancel_two_power {y : E} (hy : y ∈ D)
    {j : ℕ} (yj : y ^ (2 ^ j) ∈ C) (least : ∀ t < j, y ^ (2 ^ t) ∉ C)
    (i : ℕ) (le : i ≤ j) {x : E} (hx : x ∈ D) (com : Commute x y)
    (xi : x ^ (2 ^ i) ∈ C) : ∃ n : ℕ, x * y ^ n ∈ C := by
  induction i generalizing x with
  | zero => exact ⟨0, by simpa using xi⟩
  | succ i ih =>
    by_cases h : x ^ (2 ^ i) ∈ C
    · exact ih (by omega) hx com h
    let d := j - (i + 1)
    have eq : (y ^ (2 ^ d)) ^ (2 ^ i) = y ^ (2 ^ (j - 1)) := by
      rw [← pow_mul, ← pow_add, show d + i = j - 1 by omega]
    have a : (x ^ (2 ^ i)) ^ 2 ∈ C := by rwa [← pow_mul, ← pow_succ]
    have b : (y ^ (2 ^ (j - 1))) ^ 2 ∈ C := by
      rwa [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hit : (x * y ^ (2 ^ d)) ^ (2 ^ i) ∈ C := by
      rw [(com.pow_right _).mul_pow, eq]
      exact unique _ (D.pow_mem hx _) _ (D.pow_mem hy _) a b h (least _ (by omega))
    obtain ⟨n, hn⟩ := ih (by omega) (D.mul_mem hx (D.pow_mem hy _))
      (com.mul_left ((Commute.refl y).pow_left _)) hit
    exact ⟨2 ^ d + n, by rwa [pow_add, ← mul_assoc]⟩

/-- If all nontrivial involutory actions agree, one member of any
commuting pair can be cancelled by a power of the other on the 2-part. -/
theorem exists_odd_power_product_mem [Finite E] {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (com : Commute x y) :
    ∃ m n : ℕ, Odd m ∧ (x ^ m * y ^ n ∈ C ∨ y ^ m * x ^ n ∈ C) := by
  classical
  obtain ⟨k, m, odd, size⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := E)).ne'
  have ex (a : E) : ∃ i : ℕ, (a ^ m) ^ (2 ^ i) ∈ C := by
    refine ⟨k, ?_⟩
    rw [← pow_mul, mul_comm, ← size, pow_card_eq_one']
    exact C.one_mem
  have eq := (com.pow_left m).pow_right m
  rcases le_total (Nat.find (ex x)) (Nat.find (ex y)) with le | le
  · obtain ⟨n, h⟩ := cancel_two_power unique (D.pow_mem hy m) (Nat.find_spec (ex y))
      (fun _ => Nat.find_min (ex y)) _ le (D.pow_mem hx m) eq (Nat.find_spec (ex x))
    exact ⟨m, m * n, odd, Or.inl (by rwa [pow_mul])⟩
  · obtain ⟨n, h⟩ := cancel_two_power unique (D.pow_mem hx m) (Nat.find_spec (ex x))
      (fun _ => Nat.find_min (ex x)) _ le (D.pow_mem hy m) eq.symm (Nat.find_spec (ex y))
    exact ⟨m, m * n, odd, Or.inr (by rwa [pow_mul])⟩

end CatLib
