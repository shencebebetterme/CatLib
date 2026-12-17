/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:47:15 +08:00
-/
import CatLib.TensorCategory.Module.SimpleAlgebraDual

/-! The simple algebra step in the corrected proof of EGNO Theorem 8.12.3.
No semisimplicity, separability, or characteristic-zero assumption is required. -/

noncomputable section
open CategoryTheory CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] (A : Mon C)
    [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]

example : IsExactModuleAction C (RightModules A.X) :=
  Bimodule.exact_of_simple k A

example : FiniteTensorCategory k (DualModuleCategory C (RightModules A.X) k) :=
  Bimodule.finiteTensorOfSimple k A

#print axioms CatLib.FiniteAbelianCategory.exists_projective_cover
#print axioms CatLib.IsProjectiveCover.biproduct_map
#print axioms CatLib.exists_minimal_projective_ratio
#print axioms CatLib.exists_stable_cover
#print axioms CatLib.exact_of_stable_radical_zero
#print axioms CatLib.Bimodule.stableRadical_zero_of_simple
#print axioms CatLib.Bimodule.exact_of_simple
#print axioms CatLib.Bimodule.linearModuleCategory
#print axioms CatLib.Bimodule.simple_dual_unit
#print axioms CatLib.Bimodule.finiteTensorOfSimple
