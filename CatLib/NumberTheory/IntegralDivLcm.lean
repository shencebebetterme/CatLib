/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Least common multiples and divisibility in the ring of algebraic integers -/

@[expose] public section
namespace ModularData

open Finset

variable {k : Type*} [Field k] [CharZero k]

/-- If `a / m` and `a / n` are algebraic integers, so is `a / lcm m n`. -/
theorem isIntegral_div_lcm {a : k} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : IsIntegral ℤ (a / (m : k))) (h2 : IsIntegral ℤ (a / (n : k))) :
    IsIntegral ℤ (a / (Nat.lcm m n : k)) := by
  have hg : (Nat.gcd m n : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n := Nat.gcd_eq_gcd_ab m n
  have hl : (Nat.gcd m n : k) * (Nat.lcm m n : k) = m * n := by
    rw [← Nat.cast_mul, Nat.gcd_mul_lcm, Nat.cast_mul]
  have hg' : (Nat.gcd m n : k) = m * (Nat.gcdA m n : k) + n * (Nat.gcdB m n : k) := by
    have := congrArg (Int.cast : ℤ → k) hg
    push_cast at this
    exact this
  have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hl0 : (Nat.lcm m n : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.lcm_ne_zero hm hn)
  have hg0 : (Nat.gcd m n : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)).ne'
  have key : a / (Nat.lcm m n : k)
      = (Nat.gcdA m n : ℤ) • (a / (n : k)) + (Nat.gcdB m n : ℤ) • (a / (m : k)) := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    have h3 : a / (Nat.lcm m n : k) = a * (Nat.gcd m n : k) / (m * n) := by
      rw [← hl]
      field_simp
    rw [h3, hg']
    field_simp
  rw [key]
  exact (h2.smul _).add (h1.smul _)

/-- If `a` and all `a / n i` are algebraic integers, so is `a` divided by the least common
multiple of the `n i`. -/
theorem isIntegral_div_finset_lcm {ι : Type*} {a : k} (s : Finset ι) (n : ι → ℕ)
    (ha : IsIntegral ℤ a) (hn : ∀ i ∈ s, n i ≠ 0)
    (h : ∀ i ∈ s, IsIntegral ℤ (a / (n i : k))) :
    IsIntegral ℤ (a / ((s.lcm n : ℕ) : k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | insert i s hi ih =>
    rw [Finset.lcm_insert]
    have hs : s.lcm n ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨j, hj, hj0⟩
      exact hn j (Finset.mem_insert_of_mem hj) hj0
    exact isIntegral_div_lcm (hn i (Finset.mem_insert_self i s)) hs
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
        fun j hj => h j (Finset.mem_insert_of_mem hj))

end ModularData
