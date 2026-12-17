/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:50:52 +08:00
-/
import CatLib.TensorCategory.Center.FiniteMoritaCriterion

open CategoryTheory CatLib

universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B]
    [FiniteTensorCategory k B] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]

-- Neither semisimplicity nor a characteristic restriction enters this equivalence.
example : AreCategoricallyMoritaEquivalent.{max u v,v} k C B ↔ HaveEquivalentCenters k C B :=
  finiteMoritaEquivalent_iff_equivalentCenters

example (E : LinearBraidedEquivalence k (Center B) (Center C)) :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B :=
  E.moritaOfFiniteCenters

#print axioms Bimodule.AlgebraQuotient.monObj
#print axioms Bimodule.simple_regular_of_quotients
#print axioms Bimodule.exists_simple_quotient
#print axioms CentralEnd.simple_transported_regular
#print axioms CentralEnd.exists_simple_transported_quotient
#print axioms CentralEnd.fullCenterMap
#print axioms CentralEnd.fullCenterMap_mono
#print axioms FullCenter.canonicalComparison_isIso
#print axioms FullCenter.canonicalComparison_isMonHom
#print axioms CenterOpposite.comparison_isIso
#print axioms CenterOpposite.comparison_isMonHom
#print axioms CentralEnd.moduleCenterEquivalence
#print axioms CentralEnd.morita_reverse_dual
#print axioms CentralEnd.morita_of_simple_quotient
#print axioms LinearBraidedEquivalence.moritaOfFiniteCenters
#print axioms finiteMoritaEquivalent_iff_equivalentCenters
