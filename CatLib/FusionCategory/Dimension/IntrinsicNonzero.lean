/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:37:24 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
import CatLib.QuantumTopology.GlobalDimension
import Canon.TensorCat.GlobalDim.Proofs

/-! # Nonvanishing of the intrinsic dimension in characteristic zero (R220) -/

public section
namespace CatLib
open CategoryTheory

variable (k : Type*) [Field k]

theorem FusionCategory.intrinsicDim_ne_zero [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] : intrinsicDim k C ≠ 0 := by
  let := QuantumTopology.isFusion k C
  rw [← QuantumTopology.globalDim]
  exact TensorCat.globalDim_ne_zero_proved k C

end CatLib
