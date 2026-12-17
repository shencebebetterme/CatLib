/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:59:49 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingPrime
public import CatLib.GroupTheory.SimplePrimeTable
public import CatLib.RepresentationTheory.Projective.HowlettIsaacs

/-! # Verified cases of the simple group input to Howlett–Isaacs -/

public section
namespace CatLib.HasHowlettIsaacsPrime

universe w

/-- The alternating groups of all degrees at least five. -/
theorem alternating {α : Type*} [DecidableEq α] [Fintype α] (hn : 5 ≤ Nat.card α) :
    HasHowlettIsaacsPrime.{w} (alternatingGroup α) := by
  obtain ⟨p, hp, d, mp, cp⟩ := howlettIsaacs_alternating.{w} hn
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, d, mp.central, cp⟩

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]

/-- The numerical test of Lemma 2.2. -/
theorem of_factorial (nonab : ¬ IsMulCommutative S) {p : ℕ} (prime : p.Prime)
    (dvd : p ∣ Nat.card S) (sq : ¬ p ^ 2 ∣ Nat.card S)
    (fac : ¬ Nat.card S ∣ p.factorial / 2) : HasHowlettIsaacsPrime.{w} S := by
  obtain ⟨mp, cp⟩ := howlettIsaacs_of_factorial.{w} nonab prime sq fac
  have : Fact p.Prime := ⟨prime⟩
  exact ⟨p, prime, dvd, mp.central, cp⟩

/-- Applies directly to any simple section with alternating group order. -/
theorem of_alternating_order (nonab : ¬ IsMulCommutative S) {n : ℕ}
    (hn : 5 ≤ n) (card : 2 * Nat.card S = n.factorial) : HasHowlettIsaacsPrime.{w} S := by
  obtain ⟨p, hp, d, mp, cp⟩ := howlettIsaacs_of_alternating_order.{w} nonab hn card
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, d, mp.central, cp⟩

/-- All forty orders treated numerically in Howlett–Isaacs §2. -/
theorem of_table (nonab : ¬ IsMulCommutative S)
    (card : Nat.card S ∈ howlettIsaacsTable.map Prod.fst) : HasHowlettIsaacsPrime.{w} S := by
  obtain ⟨p, hp, d, mp, cp⟩ := howlettIsaacs_of_table.{w} nonab card
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, d, mp.central, cp⟩

end CatLib.HasHowlettIsaacsPrime
