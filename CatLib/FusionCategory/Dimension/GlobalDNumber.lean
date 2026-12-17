/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:18:34 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Sphericalization.DimensionComparison
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient

/-! # The intrinsic d-number criterion on the self-dual sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory FusionCenter

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The signed dimension in the self-dual presentation is the intrinsic
dimension of the underlying category. -/
theorem signedSquaredDimension_isDNumber (sd : SelfDualSimples C) : IsDNumber (signedSquaredDimension sd) := by
  rw [signedSquaredDimension_eq sd (simpleDoubleDualIso (C := C) ℂ)]
  exact IntrinsicSphericalization.intrinsicDimension_isDNumber _

/-- All coefficient divisibilities for the actual signed minimal polynomial. -/
theorem signedSquaredDimension_ostrik (sd : SelfDualSimples C) :
    OstrikCoefficientCriterion (minpoly ℤ (signedSquaredDimension sd)) := by
  rw [signedSquaredDimension_eq sd (simpleDoubleDualIso (C := C) ℂ)]
  exact IntrinsicSphericalization.intrinsicDimension_ostrik _

end CatLib.SelfDualSphericalization
