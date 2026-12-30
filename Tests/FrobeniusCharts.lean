/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:48:06 +08:00
-/
import CatLib.FusionCategory.Frobenius.ConfigurationAction
import CatLib.FusionCategory.Frobenius.ResidueDegrees
import CatLib.FusionCategory.Frobenius.LocalCocycleTests
import CatLib.FusionCategory.Frobenius.DerivativeUnits
import Lean.Util.CollectAxioms

/-! Curve inertia on the arithmetic and geometric chart groups. -/

open CatLib.Frobenius.External.Companion
open Affine Affine.NormalExtension ColoredCoordinates

variable {k J : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {C : Constants P k} {D : MvPolynomial J k} (X : OpenChart C D)
    (H : Subgroup P.G) (r : ℕ)

example (a : P.G) (m : a ∈ P.curveInertia D) (h : a ∈ H) :
    ∃ x, X.π a = X.i x ∧ X.s H r (x^r) = 1 := by
  obtain ⟨x,hx,e⟩ := X.geometric H m h
  exact ⟨x,e,X.kills H r x hx⟩

example {I : Type 1} {n : ℕ} {w : Fin n → I} {M : NormalExtension (Base w k)}
    (Y : RootFrame M) {b : Y.extension.G}
    (q : b ∈ Y.extension.curveInertia (RootFrame.orderedDivisor w k)) :
    Y.forget b ∈ M.curveInertia (divisor w k) ∧ Y.perm (Y.forget b) = 1 :=
  ⟨Y.forget_curve q,Y.ordered_mem b⟩

open Lean in
run_cmd do
  for name in [``Unramified.specialize_at, ``Constants.degree_of_residue, ``map_constants,
      ``occurs_of_residue, ``curve_conj, ``curve_pow,
      ``CurveOrders.descend, ``OpenChart.full, ``OpenChart.inclusion,
      ``OpenChart.Action.extend, ``OpenChart.Action.square, ``OpenChart.Action.onto,
      ``OpenChart.Action.orders, ``RootFrame.forget_curve, ``RootFrame.ordered_factor,
      ``extend_normalization, ``lift_with_constants, ``PrimeAction.deck,
      ``PrimeAction.on_fundamental, ``OpenChart.action_of_iterate,
      ``RootFrame.shift_ordered, ``configuration_action, ``adicCocycles.finite_test,
      ``root_localization, ``derivative_mem] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
