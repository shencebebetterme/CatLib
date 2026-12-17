/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:46:47 +08:00
-/
import CatLib.FusionCategory.Grading.PointedCentralizer

open CategoryTheory CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

example : adjointSubcategory (braidedCentralizer S.property) ≤
    braidedCentralizer (commutatorSubcategory S.property) := adjoint_centralizer_le_centralizer_commutator S

#print axioms CatLib.adjoint_centralizer_eq_centralizer_commutator
#print axioms CatLib.tensor_dual_trivial_iff_invertible
#print axioms CatLib.adjoint_pointed_centralizers

