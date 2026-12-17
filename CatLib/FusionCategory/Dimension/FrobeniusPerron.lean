/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:51:10 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionRules
public import CatLib.TensorCategory.Basic

/-! # Frobenius–Perron dimensions of fusion categories -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCategory

/-- The Frobenius–Perron dimension of `X` is the spectral radius of left multiplication
by `[X]` in the simple basis of the Grothendieck ring. -/
abbrev fpDim (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (X : C) : ℝ :=
  fusionFPDim k X

/-- The global Frobenius–Perron dimension is the sum of the squares of the simple
Frobenius–Perron dimensions. -/
abbrev globalFPDim (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] : ℝ :=
  fusionGlobalFPDim (C := C) k

/-- The tensor unit has Frobenius–Perron dimension one. -/
@[simp] theorem fpDim_unit (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] : fpDim k (𝟙_ C) = 1 :=
  fusionFPDim_unit k

end CatLib.FusionCategory
