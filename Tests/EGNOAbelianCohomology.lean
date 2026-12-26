/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:50:08 +08:00
-/
import CatLib.GroupTheory.AbelianTraceKernel
import CatLib.GroupTheory.SymmetricMultiplier
import CatLib.GroupTheory.AbelianTracePullback
import CatLib.GroupTheory.AbelianThreeCocycle.EilenbergMacLane
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! The first and second formulas of the printed (8.12) do not give a
boundary when combined literally with (8.11). Over ℂ, let G = ℤ/3 and
let j(1,2)=2, with every other value 1. The right hexagon on (1,1,1)
has left side 8 and right side 2. -/

open CatLib CatLib.AbelianThreeCocycle

namespace PrintedCoboundary

abbrev G := Multiplicative (ZMod 3)
noncomputable def two : ℂˣ := Units.mk0 2 (by norm_num)
noncomputable def j (x y : G) : ℂˣ := if x.toAdd = 1 ∧ y.toAdd = 2 then two else 1

example : ¬ Laws (associatorCoboundary j) (fun x y => j x y / j y x) := by
  intro h
  let g : G := Multiplicative.ofAdd 1
  have e := congrArg (fun u : ℂˣ => (u : ℂ)) (h.hexagon_right g g g)
  have a : j g g = 1 := by apply ite_eq_right; decide
  have b : j g (g*g) = two := by apply ite_eq_left; decide
  have c : j (g*g) g = 1 := by apply ite_eq_right; decide
  norm_num [associatorCoboundary, a, b, c, two] at e

example : Laws (associatorCoboundary j) (fun x y => j y x / j x y) := (boundary G ℂˣ j).property

end PrintedCoboundary

variable {G A : Type*} [CommGroup G] [CommGroup A]

example [Finite G] (q : quadraticForms G A) : ∃ v : Cohomology G A, trace G A v = q :=
  trace_surjective q

#print axioms Laws.preMetricForm
#print axioms trace_mk
#print axioms exists_bicharacter_of_halves
#print axioms trace_surjective_of_odd
#print axioms exists_cocycle_of_cyclic
#print axioms trace_surjective
#print axioms trace_injective
#print axioms traceEquiv
#print axioms exists_gauge_of_symmetric
#print axioms boundary_eq_iff

-- No finiteness and no roots are required for injectivity.
example (v w : cocycles G A) (h : ∀ x, v.val.2 x x = w.val.2 x x) :
    (QuotientGroup.mk v : Cohomology G A) = QuotientGroup.mk w :=
  (class_eq_iff_diagonal v w).mpr h

example {k : Type*} [Field k] [IsAlgClosed k] (z : Cohomology G kˣ) :
    (traceEquivUnits G k).symm (trace G kˣ z) = z :=
  (traceEquivUnits G k).symm_apply_apply _

#print axioms traceEquivUnits
#print axioms traceEquivOfDivisible
#print axioms cochain_iff_diagonal
#print axioms trace_pullClass
