/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:17:23 +08:00
-/
module

public import CatLib.Modular.NondegenerateSMatrix
public import CatLib.Modular.SplitCriterion
public import CatLib.FusionCategory.Center.BraidedPairS
public import CatLib.FusionCategory.Center.SphericalModularity
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The categorical S-matrix criterion

The nondegeneracy criterion applies over every algebraically closed field.
See EGNO, Theorem 8.20.7.
-/

@[expose] public section
noncomputable section
open CategoryTheory Matrix MonoidalCategory
open scoped Classical Kronecker ComplexConjugate
namespace CatLib
open FusionCenter
attribute [local instance] centerRigid CategoryTheory.Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C]

/-- Over an algebraically closed field, the ribbon S-matrix
is invertible exactly when the Müger center consists of sums of the unit. -/
theorem RibbonStructure.isModular_iff_isMugerNondegenerate_over (k : Type*) [Field k]
    [IsAlgClosed k] [BraidedFusionCategory k C] (r : RibbonStructure C) :
    r.IsModular k ↔ IsMugerNondegenerate C :=
  r.isModular_iff_trivialMuger k

/-- The categorical S-matrix criterion for complex ribbon fusion categories. -/
theorem RibbonStructure.isModular_iff_isMugerNondegenerate [BraidedFusionCategory ℂ C] (r : RibbonStructure C) :
    r.IsModular ℂ ↔ IsMugerNondegenerate C := r.isModular_iff_isMugerNondegenerate_over ℂ

end CatLib
