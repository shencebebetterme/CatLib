/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:46:11 +08:00
-/
import CatLib.FusionCategory.Symmetric.PositiveSymmetry

/-! # Parity, the canonical trace and super fiber functors -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

example (p : Parity C) (X : C) :
    (letI := p.koszul ℂ; symmetricDimension ℂ X) =
      ribbonTrace ℂ (symmetricRibbon C) X (p.app X) :=
  p.dimension_koszul ℂ X

example : ∃ p : Parity C, letI := p.koszul ℂ; IsPositiveSymmetric C :=
  exists_positive_symmetry C

example (p : Parity C) (h : letI := p.koszul ℂ; IsTannakian ℂ C) :
    IsSuperTannakian ℂ C :=
  p.isSuperTannakian_of_koszul ℂ h

#print axioms PivotalStructure.dim_sq_eq
#print axioms PivotalStructure.ratio_square
#print axioms PivotalStructure.parity
#print axioms Parity.unit
#print axioms Parity.map_monoidal
#print axioms Parity.dimension_koszul
#print axioms Parity.isSuperTannakian_of_koszul
#print axioms exists_positive_symmetry
