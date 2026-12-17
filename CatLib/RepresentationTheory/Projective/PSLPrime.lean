/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:43:20 +08:00
-/
module

public import CatLib.GroupTheory.PSLPrimeArithmetic
public import CatLib.GroupTheory.PSLPrimeCriterion
public import CatLib.RepresentationTheory.Projective.PSL2Prime

/-! # Howlett–Isaacs Theorem 2.1 for PSLₙ over finite fields, n ≥ 4

Bertrand's postulate gives a prime between n/2 and n. Choose a second
prime for which the field order has this multiplicative order, and use
the affine subgroup associated with that extension degree. In dimension
three the same method applies to any odd prime dividing q+1.
-/

public section
namespace CatLib.HasHowlettIsaacsPrime

open scoped MatrixGroups
open PSLPrime

universe w
variable {F : Type*} [Field F] [Finite F] {n : ℕ}

/-- The simple group input for all projective special linear groups
of degree at least four. -/
theorem psl_of_four_le (F : Type*) [Field F] [Finite F] (hn : 4 ≤ n) :
    HasHowlettIsaacsPrime.{w} PSL(n,F) := by
  obtain ⟨d,p,hd,lo,hi,hp,cop,ord⟩ :=
    exists_order_prime hn (show 2 ≤ Nat.card F from Finite.one_lt_card)
  obtain ⟨dvd,mp,cp⟩ := criterion.{w} hd lo hi hp cop ord
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,dvd,mp.central,cp⟩

/-- The quadratic extension also handles dimension three whenever q+1
has an odd prime divisor. -/
theorem psl3_of_odd_dvd {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (dvd : p ∣ Nat.card F + 1) :
    HasHowlettIsaacsPrime.{w} PSL(3,F) := by
  obtain ⟨cop,ord⟩ := exists_order_prime_three Finite.one_lt_card hp odd dvd
  obtain ⟨div,mp,cp⟩ := criterion.{w} (n := 3) (by decide) (by decide) (by decide) hp cop ord
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,div,mp.central,cp⟩

end CatLib.HasHowlettIsaacsPrime
