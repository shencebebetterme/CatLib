/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:34:17 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Braided.IntrinsicForm
public import CatLib.FusionCategory.Pointed.Braided.Transport
public import CatLib.FusionCategory.Pointed.InvertibleLabels

/-! # The pre-metric group of the invertible part

The order of the invertible group is bounded by the global Frobenius–Perron
dimension. The quadratic form and its transport are defined for arbitrary
braided finite tensor categories in the imported UnitForm module.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding

open CategoryTheory MonoidalCategory ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]

variable (k C) in
theorem raw_bound :
    Finite (Skeleton C)ˣ ∧
      (Nat.card (Skeleton C)ˣ : ℝ) ≤ fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k C
  refine ⟨finiteUnits k C, ?_⟩
  rw [← fpDim_invertibles k, ← fpDim_top]
  exact strictMono_fpDim.monotone le_top

end CatLib.PointedBraiding
