/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:13:45 +08:00
-/
import CatLib.FusionCategory.Symmetric.Dominant

open CatLib CategoryTheory

example {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C]
    [FusionCategory ℂ D] [SymmetricCategory C] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] [F.Linear ℂ] [F.Additive] (h : IsDominant F) :
    IsTannakian ℂ C ↔ IsTannakian ℂ D :=
  isTannakian_iff_of_dominant F h

#print axioms symmetricDimension_map
#print axioms IsTannakian.of_dominant_of_super
#print axioms isTannakian_iff_of_dominant
