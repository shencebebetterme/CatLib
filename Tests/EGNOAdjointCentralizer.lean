/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:42:55 +08:00
-/
import CatLib.FusionCategory.Grading.AdjointCentralizer

open CategoryTheory CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

example : projectiveCentralizer k S.property = commutatorSubcategory (braidedCentralizer S.property) :=
  (braidedCentralizer_adjoint_eq_projective S).symm.trans (braidedCentralizer_adjoint_eq_commutator S)

#print axioms CatLib.braidedCentralizer_adjoint_eq_projective
#print axioms CatLib.braidedCentralizer_adjoint_eq_commutator

