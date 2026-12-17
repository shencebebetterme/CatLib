/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:30:50 +08:00
-/
import CatLib.Modular.WZW.Spherical

/-! # Spherical traces in the integral weight category -/

open CatLib CatLib.WZW CategoryTheory
noncomputable section
variable (t : DynkinType) (k : ℕ)

example : SphericalCategory (t.WeightModules k) := t.weightSphericalCategory k

example (X : t.WeightModules k) (f : X ⟶ X) :
    (t.weightPivotal k).leftTrace f = (t.weightPivotal k).rightTrace f :=
  t.weightPivotal_isTraceSpherical k f

example (X : t.GradedRep k) (f : X.obj ⟶ X.obj) :
    (t.pivotal k).leftTrace f = (t.pivotal k).rightTrace f :=
  t.pivotal_traces_eq_of_graded k X.property f

example : (DynkinType.G₂.weightPivotal 1).IsSpherical :=
  DynkinType.G₂.weightPivotal_isSpherical 1

example : ((DynkinType.A 1).pivotal k).IsTraceSpherical :=
  (DynkinType.A 1).pivotal_isTraceSpherical_rankOne k rfl

#print axioms QuantumGroup.CasimirTrace.trace_reflection
#print axioms DynkinType.pivotal_isTraceSpherical_rankOne
#print axioms DynkinType.trace_phaseOperator_reflect
#print axioms DynkinType.weightSphericalCategory
