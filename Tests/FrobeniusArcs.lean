/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:14:14 +08:00
-/
import CatLib.FusionCategory.Frobenius.ArcUnramified
import CatLib.FusionCategory.Frobenius.CurveDenominators
import CatLib.FusionCategory.Frobenius.UnramifiedTests
import CatLib.FusionCategory.Frobenius.SeparableReduction
import CatLib.FusionCategory.Frobenius.CurveSamples
import CatLib.FusionCategory.Frobenius.TraceClasses
import CatLib.FusionCategory.Frobenius.PairedSpecialization
import Lean.Util.CollectAxioms

/-! Regression checks for testing point inertia with additive arcs. -/

open CatLib.Frobenius.External.Companion.Affine Jets

variable {J k : Type} [Field k] [Finite J] {D : MvPolynomial J k}
    [IsIntegrallyClosed (MvPolynomial J k)]

example {H : Subgroup (Deck (MvPolynomial J k))} [H.Normal]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hc : IsClosed (H : Set (Deck (MvPolynomial J k))))
    (regular : ∀ s, Fixed H s →
      Regular p (algebraMap (MvPolynomial J k) (LiftRing (MvPolynomial J k))) D s) :
    (NormalExtension.generic (MvPolynomial J k)).inertia D ⊆ (H : Set (Deck (MvPolynomial J k))) :=
  inertia_le hc regular

open Lean in
run_cmd do
  for name in [``Jets.extend_base, ``Jets.arc_detect, ``Jets.clear,
      ``Jets.separate, ``Jets.shrink, ``Jets.equation,
      ``Jets.inertia_le, ``Jets.pole, ``Jets.LocalBound.clears,
      ``Jets.power_separable, ``Jets.unramified_of_tests,
      ``Jets.supply, ``Jets.geometric_sample,
      ``NormalExtension.Specialization.pair, ``Jets.ClassValues.agrees_dense,
      ``Jets.ClassValues.belongs, ``Jets.ClassValues.near] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
