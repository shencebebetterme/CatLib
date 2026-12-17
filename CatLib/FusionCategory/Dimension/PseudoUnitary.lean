/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.Pivotal.Basic

/-! # Pseudo-unitary fusion categories -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

/-- A complex fusion category whose categorical dimension equals its Frobenius–Perron
dimension (EGNO Definition 9.4.4). -/
class PseudoUnitaryFusionCategory (C : Type*) [Category* C] extends FusionCategory ℂ C where
  /-- The equality of dimensions is independent of the double-dual identifications. -/
  pseudoUnitary : IsPseudoUnitary C

/-- Equip a complex fusion category with the equality of its two global dimensions. -/
abbrev PseudoUnitaryFusionCategory.ofExisting (C : Type*) [Category* C] [FusionCategory ℂ C]
    (h : IsPseudoUnitary C) : PseudoUnitaryFusionCategory C where
  toFusionCategory := inferInstance
  pseudoUnitary := h

end CatLib
