/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:43:09 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.TwistFiber

noncomputable section

open CategoryTheory CatLib CatLib.FiniteGroupRepresentations
open scoped MonoidAlgebra

universe u v
variable (k : Type u) (G : Type v) [Field k] [Group G]

#check FiberFunctor.finiteClassesEquiv
#check FiberFunctor.reindexClasses
#check groupAlgebra_single
#check twistFiber_μ_apply
#check twistFiberClassification
#check twistFiberClassification_mk
#check twistFiber_iso_iff
#check exists_twistFiber

example : (groupAlgebraFunctor k G).IsEquivalence := inferInstance
example : (groupAlgebraFunctor k G).Monoidal := inferInstance
example : (groupAlgebraFunctor k G).Linear k := inferInstance

variable [Finite G]

example (P : FiniteFiberFunctor k (FDRep k G)) :
    ∃ J : BialgebraTwist k k[G], P ≈ twistFiber k G J :=
  exists_twistFiber k G P

example (J K : BialgebraTwist k k[G]) :
    twistFiber k G J ≈ twistFiber k G K ↔ J.GaugeEquivalent K :=
  twistFiber_iso_iff k G J K

#print axioms FiberFunctor.finiteClassesEquiv
#print axioms FiberFunctor.reindexClasses
#print axioms groupAlgebraFunctor_equivalence
#print axioms groupAlgebraFunctor_monoidal
#print axioms twistFiber_μ_apply
#print axioms twistFiberClassification
#print axioms twistFiberClassification_mk
#print axioms twistFiber_iso_iff
#print axioms exists_twistFiber
