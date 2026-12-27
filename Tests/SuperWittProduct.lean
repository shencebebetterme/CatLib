/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:03:41 +08:00
-/
import CatLib.FusionCategory.SuperWitt.ProductExistence

/-! # Representatives of super-Witt classes over arbitrary base fields -/

open CategoryTheory CatLib CatLib.SuperWitt

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

example (X Y : Model k) :
    ∃ Z : Model k, Nonempty (Product X Y Z) ∧
      classOf Z = classOf X + classOf Y ∧
      fusionGlobalFPDim (C := Z.C) k * 2 =
        fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.C) k := by
  obtain ⟨Z,⟨p⟩⟩ := exists_product X Y
  let := SimpleClass.fintype k Z.C
  exact ⟨Z,⟨p⟩,p.add.symm,p.fpDim.symm⟩

example (x : SuperWittGroup k) :
    ∃ X : Model k, IsCompletelyAnisotropic k X.C ∧ classOf X = x :=
  exists_anisotropic x
