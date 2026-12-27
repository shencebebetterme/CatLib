/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:12:43 +08:00
-/
import CatLib.FusionCategory.SuperWitt.ExtensionTransfer

/-! # Minimal extensions and lifts across fields of characteristic zero -/

open CategoryTheory CatLib CatLib.SuperWitt

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

example (X : Model k) : ∃ (T : Witt.Model k) (i : LinearBraidedEmbedding k X.C T.C),
    IsMinimalExtension X T i ∧
    fusionGlobalFPDim (C := T.C) k = 2 * fusionGlobalFPDim (C := X.C) k ∧
    baseChange k (Witt.classOf T) = classOf X := by
  obtain ⟨T,i,m⟩ := X.exists_minimalExtension_over
  exact ⟨T,i,m,((isMinimalExtension_iff i).mp m).symm,baseChange_of_minimalExtension i m⟩

example : Function.Surjective (baseChange k) := baseChange_surjective_over
