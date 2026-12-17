/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticOrbitArithmetic
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticConductorProfiles
public import CatLib.NumberTheory.QuadraticIntegerCoordinates

/-! # Integral coordinates for the two real embeddings in §3.4 -/

@[expose] public section
noncomputable section
namespace Papers.Rank4.QuadraticConductor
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

end Papers.Rank4.QuadraticConductor
