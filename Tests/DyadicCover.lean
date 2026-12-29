/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:59:48 +08:00
-/
module

import CatLib.Classification.RankFive.DyadicCover

/-! # The spherical cover computes the pairing without an arithmetic hypothesis -/
open CategoryTheory CatLib CatLib.RankFive CatLib.BalancedCover

example {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (e : Fin 5 ≃ SimpleClass C) (e0 : e 0 = fusionUnitClass ℂ)
    {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (a : DyadicCharacterTable K A (fun i j l => (categoryTable ℂ e i j l : ℤ)))
    (b : DyadicCharacterTable K B (fun i j l => signedCoefficient C (e i) (e j) (e l))) :
    ∃ i, ∑ j, A i j ^ 2 = ∑ j, B 0 j ^ 2 := by
  obtain ⟨π,hπ⟩ := cover_codegrees_match K e e0 a b _ _ (fun _ => rfl) (fun _ => rfl)
  exact ⟨π 0,hπ 0⟩

#print axioms CatLib.weighted_orthogonal_row_sum
#print axioms CatLib.IntrinsicSphericalization.ordinary_sub_signed_power_moment
#print axioms CatLib.RankFive.cover_codegrees_match
