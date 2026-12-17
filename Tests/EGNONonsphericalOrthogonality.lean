/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:51:47 +08:00
-/
import CatLib.FusionCategory.NonsphericalOrthogonality

open CatLib CatLib.BraidedFusionTrace CategoryTheory
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)

example (h : IsUnit (normalizedSMatrix ψ)) :
    categoricalDimOfIso k (fun i => ψ.app i.rep) ≠ 0 :=
  categoricalDim_ne_zero_of_normalizedSMatrix_isUnit ψ h

#print axioms categoricalDim_ne_zero_of_normalizedSMatrix_isUnit
#print axioms normalizedS_orthogonality
#print axioms normalizedS_weighted_sum
