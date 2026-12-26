/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:33:00 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.RibbonClasses
import CatLib.HopfAlgebra.FiniteModuleRep.RibbonCounterexample

/-! EGNO 8.11.2. Recovery on isomorphism classes uses finite dimensionality
and monoidal identification of the forgetful functors. The general forward
map and the counterexample require neither restriction. -/

open CatLib CatLib.QuasitriangularStructure

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H) (r s : q.RibbonElement)

example (h : q.RibbonIsomorphic r s) :
    q.RibbonFiberEquivalent r.toRibbonStructure s.toRibbonStructure :=
  q.ribbonFiberEquivalent_of_isomorphic h

example [FiniteDimensional k H] :
    q.ribbonClassEquiv (Quotient.mk q.ribbonSetoid r) =
      Quotient.mk q.ribbonFiberSetoid s.toRibbonStructure ↔ q.RibbonIsomorphic r s := by
  rw [q.ribbonClassEquiv_mk]
  exact Quotient.eq.trans (q.ribbonFiberEquivalent_iff r s)

example (k : Type*) [Field k] :
    ¬Function.Injective ((fun r => RibbonElement.toRibbonStructure r) :
      (InvisibleInvolution.triangular k).RibbonElement → (InvisibleInvolution.triangular k).RepRibbon) := by
  intro h
  apply (InvisibleInvolution.distinct_classes_same_twist k).1
  exact congrArg (Quotient.mk _) (h (InvisibleInvolution.twists_equal k))

#print axioms ribbonIsomorphic_equivalence
#print axioms restrictBraided
#print axioms ribbonFiberEquivalent_of_isomorphic
#print axioms CatLib.FiniteModuleRep.endBialgEquivOfLarge
#print axioms CatLib.FiniteModuleRep.pullbackAut
#print axioms CatLib.FiniteModuleRep.pullbackAut_tensor
#print axioms fiber_crossing
#print axioms pullback_preservesR
#print axioms pullback_ribbon
#print axioms ribbonFiberEquivalent_iff
#print axioms ribbonFiberEquivalent_equivalence
#print axioms ribbonClassEquiv
#print axioms ribbonClassEquiv_mk
#print axioms InvisibleInvolution.invisible
#print axioms InvisibleInvolution.infinite_dimensional
#print axioms InvisibleInvolution.hiddenRibbon
#print axioms InvisibleInvolution.distinct_classes_same_twist

example {A : Type*} [Ring A] [HopfAlgebra k A] (p : QuasitriangularStructure k A)
    (e : H ≃ₐc[k] A) (h : MapsR q p e) :
    (h.ribbonEquiv r).v.val = e r.v.val :=
  RibbonElement.map_val h r

#print axioms RibbonElement.isRibbonElement
#print axioms ribbonEquiv
#print axioms MapsR.ribbonEquiv
#print axioms ribbonIsomorphic_iff_map
