/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:02:12 +08:00
-/
module

public import CatLib.GroupTheory.SL2SectionBound
public import CatLib.GroupTheory.PSLPrimeOrder
public import CatLib.GroupTheory.SymplecticArithmetic
import Mathlib.NumberTheory.Multiplicity

/-! # Detecting a prime from a large field extension subgroup

If a finite group has order dividing that of GLₙ(q) and contains a
central quotient of SL₂(qᵈ) with 2d ≤ n < 4d for an odd prime d, the
only factor contributing to the order at a prime of order 2d is q²ᵈ−1.
The subgroup test does not need a formula for the full group order.
-/

public section
namespace CatLib.SymplecticPrime

open Subgroup Matrix
open scoped MatrixGroups

universe w
variable {q p d n : ℕ}

/-- The p-part of qᵈ+1 is at most half of qᵈ−1 since
an additional factor q+1, coprime to p, divides qᵈ+1. -/
theorem small_part (hq : 2 ≤ q) (hd : 3 ≤ d) (odd : Odd d)
    (hp : p.Prime) (ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i) (i : ℕ)
    (div : p^i ∣ q^d + 1) : 2 * p^i ≤ q^d - 1 := by
  have low : 8 ≤ q^d := Nat.pow_le_pow_left hq 3 |>.trans
    (Nat.pow_le_pow_right (by omega) hd)
  have nd : ¬ p ∣ q + 1 := by
    intro h
    have bad := (ord 2).mp (show p ∣ q^2 - 1 by
      rw [show q^2 - 1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1]
      exact dvd_mul_of_dvd_left h _)
    have := Nat.le_of_dvd (by decide : 0 < 2) bad
    omega
  have t : q + 1 ∣ q^d + 1 := by simpa using odd.nat_add_dvd_pow_add_pow q 1
  have co := (hp.coprime_iff_not_dvd.mpr nd).pow_left i
  have le := Nat.le_of_dvd (Nat.succ_pos _) (co.mul_dvd_of_dvd_of_dvd div t)
  have three := Nat.mul_le_mul_left (p^i) (show 3 ≤ q+1 by omega)
  omega

/-- A central quotient of SL₂(E) inside a section of GLₙ(F) detects
the two Howlett–Isaacs conditions. -/
theorem criterion {F E S : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Group S] [Finite S] (hd : 3 ≤ d) (odd : Odd d) (lo : 2*d ≤ n) (hi : n < 4*d)
    (hp : p.Prime) (cop : ¬ p ∣ Nat.card F) (nt : p ≠ 2)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ 2*d ∣ i)
    (size : Nat.card E = Nat.card F ^ d) (gl : Nat.card S ∣ Nat.card (GL (Fin n) F))
    (f : SL(2,E) →* S) (cent : f.ker ≤ center SL(2,E)) :
    p ∣ Nat.card S ∧ SatisfiesMp.{w} S p ∧ SatisfiesCp S p := by
  obtain ⟨m,hm,hgl⟩ := PSLPrime.gl_order_factor (by omega) lo (by omega) hp cop ord
  have eq : Nat.card F ^ (2*d) - 1 = (Nat.card E - 1) * (Nat.card E + 1) := by
    rw [mul_comm 2, pow_mul, ← size, mul_comm]
    simpa using Nat.sq_sub_sq (Nat.card E) 1
  have neg : ¬ p ∣ Nat.card E - 1 := by
    rw [size, ord]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < d) h
    omega
  have pos := (ord (2*d)).mpr dvd_rfl
  rw [eq] at pos hgl
  rw [← mul_assoc] at hgl
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have he : 4 ≤ Nat.card E := by
    rw [size]
    exact (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  apply SL2Section.criterion f cent he hp nt (hp.not_dvd_mul hm neg)
    ((hp.dvd_mul.mp pos).resolve_left neg) (gl.trans hgl.dvd)
  rw [size]
  exact small_part hq hd odd hp ord

end CatLib.SymplecticPrime
