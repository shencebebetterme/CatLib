/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:08:23 +08:00
-/
module

public import CatLib.Classification.RankFour.Unitarity
public import CatLib.Classification.RankFive.Unitarity
public import CatLib.Classification.LowRankRules

/-! # Detecting unitarizability intrinsically in small fusion categories -/

@[expose] public section
namespace CatLib.LowRankRules
open CategoryTheory GradedHilbert

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- In ranks at most five, equality of global dimension and Frobenius–Perron
dimension guarantees a unitary tensor model. No braiding or pivotal
structure is part of the input. -/
theorem unitaryModel_iff {C : Type*} [Category* C] [FusionCategory ℂ C]
    (r : Nat.card (SimpleClass C) ≤ 5) :
    Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C := by
  apply UnitaryModel.iff_of_pseudoUnitary
  intro p
  by_cases five : Nat.card (SimpleClass C) = 5
  · obtain ⟨m,⟨Q⟩⟩ := (RankFive.rank_iff_supported ⟨C⟩).mp five
    exact RankFive.unitary_of_pseudoUnitary (m := m) ⟨C,Q⟩ p
  by_cases four : Nat.card (SimpleClass C) = 4
  · obtain ⟨m,⟨Q⟩⟩ := (RankFour.rank_iff_supported ⟨C⟩).mp four
    exact RankFour.unitary_of_pseudoUnitary (m := m) ⟨C,Q⟩ p
  exact (unitary_iff_pseudoUnitary_of_rank_le_three (C := C) (by omega)).mpr p

end CatLib.LowRankRules
