/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticOrbitArithmetic
public import CatLib.Classification.RankFour.QuadraticConductorProfiles
public import CatLib.NumberTheory.QuadraticIntegerCoordinates

/-! # Integral coordinates for the two real embeddings in §3.4

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuadraticConductor
open CatLib CatLib.RankFour IntermediateField

export CatLib.QuadraticCharacter (fundamentalDiscriminant IntegerCoordinates integerCoordinates exists_squarefree_radical)

theorem fundamentalDiscriminant_range {m : ℕ} (large : 1<m) (sf : Squarefree m) :
    DiscriminantRange (fundamentalDiscriminant m) := by
  have ns : ¬4∣m := fun h => (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two) h
  unfold fundamentalDiscriminant DiscriminantRange
  split_ifs with odd
  · by_cases nine : m=9
    · subst m
      exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp sf 3 (by decide)) (by decide))
    · omega
  · omega

end CatLib.RankFour.QuadraticConductor
