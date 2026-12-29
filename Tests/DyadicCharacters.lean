/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:46:54 +08:00
-/
module

import CatLib.Classification.RankFive.DyadicCharacters

/-! # Regression tests for rank-five dyadic pairing -/

open CatLib CatLib.RankFive

-- The codegree over the zero signed character belongs to the ordinary list.
example (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {A B : Matrix (Fin 5) (Fin 5) ℂ} {M N : Fin 5 → Fin 5 → Fin 5 → ℤ}
    (a : DyadicCharacterTable K A M) (b : DyadicCharacterTable K B N)
    (cong : ∀ i j k, M i j k ≡ N i j k [ZMOD 2])
    (D E : Fin 5 → ℂ) (d : ∀ i, D i = ∑ j, A i j ^ 2) (e : ∀ i, E i = ∑ j, B i j ^ 2)
    (t : Fin 5 → ℕ → ℕ) (div : ∃ v : ℕ, ∀ j n, 2^(n-v) ∣ t j n)
    (mom : ∀ j n, (∑ i, (A i j^(2^n)/D i - B i j^(2^n)/E i)) = (t j n : ℂ)) :
    ∃ i, D i = E 0 := by
  obtain ⟨π,pair⟩ := dyadic_character_codegrees_match K a b cong D E d e t div mom
  exact ⟨π 0,pair 0⟩

#print axioms CatLib.dyadic_weights_eq
#print axioms CatLib.dyadic_codegrees_eq
#print axioms CatLib.IsMultiplicativeRow.matching
#print axioms CatLib.exists_residue_frobenius
#print axioms CatLib.dyadic_rows_injective
#print axioms CatLib.RankFive.dyadic_character_codegrees_match
