/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:34:24 +08:00
-/
import CatLib.Modular.NormalizedDual

open CategoryTheory CatLib CatLib.BraidedFusionTrace
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (ψ φ : 𝟭 C ≅ doubleDual C)
  (X Y : C) [Simple X] [Simple Y]

example : normalizedS k ψ (Xᘁ : C) Y = normalizedS k φ X (Yᘁ : C) := by
  let := simple_rightDual k Y
  rw [normalizedS_rightDual k ψ X Y, normalizedS_choice k ψ φ X (Yᘁ : C)]

#print axioms normalizedS_choice
#print axioms normalizedS_congr
#print axioms normalizedS_dual_dual
#print axioms normalizedS_rightDual
