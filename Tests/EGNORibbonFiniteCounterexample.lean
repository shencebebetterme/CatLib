/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:42:49 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.RibbonFiniteCounterexample

/-! EGNO 8.11.2. Even on a finite-dimensional function Hopf algebra,
omitting the requirement on the fiber functor identifies distinct classes. -/

open CatLib CatLib.QuasitriangularStructure CatLib.RibbonCube
open scoped CatLib.FiniteFunctions

example (k : Type*) [Field k] [CharZero k] :
    (q k).RibbonEquivalent (first k).toRibbonStructure (third k).toRibbonStructure ∧
      Quotient.mk (q k).ribbonSetoid (first k) ≠ Quotient.mk (q k).ribbonSetoid (third k) := by
  have h := unmarked_counterexample k (by norm_num)
  exact ⟨h.2.1, fun e => h.2.2.1 (Quotient.exact e)⟩

#print axioms FiniteFunctions.eval₂_ext
#print axioms FiniteFunctions.eval₃_ext
#print axioms FiniteFunctions.eval₃_deltaFirst
#print axioms FiniteFunctions.eval₃_deltaLast
#print axioms FiniteFunctions.bicharacterTwist
#print axioms FiniteFunctions.ofBicharacter
#print axioms FiniteFunctions.triangular_of_skew
#print axioms FiniteFunctions.characterRibbon
#print axioms FiniteFunctions.pullbackAut
#print axioms FiniteFunctions.pointAut_apply
#print axioms gaugeTensorIso
#print axioms gaugeMonoidal
#print axioms gaugeBraided
#print axioms ribbonEquivalent_of_gauge
#print axioms RibbonFiberEquivalent.ribbonEquivalent
#print axioms RibbonCube.gauge_identity
#print axioms RibbonCube.skew
#print axioms RibbonCube.swap_gauge
#print axioms RibbonCube.ribbonEquivalent
#print axioms RibbonCube.preserves_form
#print axioms RibbonCube.preserves_radical
#print axioms RibbonCube.not_ribbonIsomorphic
#print axioms RibbonCube.unmarked_counterexample
