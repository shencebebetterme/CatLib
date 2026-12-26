/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:37:24 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
import CatLib.FusionCategory.Dimension.GlobalDimension

/-! # Nonvanishing of the intrinsic dimension in characteristic zero (R220) -/

public section
namespace CatLib
open CategoryTheory FusionCenter

variable (k : Type*) [Field k]

theorem FusionCategory.intrinsicDim_ne_zero [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] : TensorCategory.globalDim k C ≠ 0 := by
  let := SimpleClass.fintype k C
  rw [intrinsicDim_eq k C (simpleDoubleDualIso k)]
  exact categoricalDimOfIso_ne_zero k (simpleDoubleDualIso (C := C) k)

end CatLib
