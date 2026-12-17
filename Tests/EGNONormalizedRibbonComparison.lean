/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:38:21 +08:00
-/
import CatLib.Modular.NormalizedRibbonComparison

open CategoryTheory CatLib CatLib.BraidedFusionTrace
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C) (r : RibbonStructure C)

example [Fintype (SimpleClass C)] :
    IsUnit (Matrix.of fun i j : SimpleClass C => normalizedS k ψ i.rep j.rep) ↔ r.IsModular k :=
  normalizedS_isUnit_iff_modular k ψ r

#print axioms normalizedS_eq_normalizedRibbonMatrix
#print axioms normalizedS_isUnit_iff_modular
