/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:31:23 +08:00
-/
import integrations.gln.OrderedReorders
import Lean.Util.CollectAxioms

/-! # Number-field criteria for the universal tests

These questions concern arbitrary ordered systems. The diagonal proof
of the divisibility theorem does not require the criteria as hypotheses.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Growth Growth.Association Growth.Association.Blocks
open AlgebraicPoints External External.Companion
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000

variable {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V}

theorem infinite_fan_traces (hr : 0 < r) (hn : 0 < n)
    (s : τ.IsSemisimpleRepresentation) (h : ¬ FanDetection τ) :
    ∃ g : Ordered r n, {x : ℂ | ∃ π, SameData τ π ∧ character π g = x}.Infinite :=
  Association.infinite_fan_traces (Bands.weighted_ordered _ _ hr hn) hr s h

theorem infinite_face_traces (hr : 0 < r) (size : 5 ≤ n)
    (s : τ.IsSemisimpleRepresentation) (b : Undetected τ) :
    ∃ g : Ordered r n,
      {x : ℂ | ∃ π, SameData τ π ∧ Undetected π ∧ character π g = x}.Infinite :=
  (Bands.weighted_faces _ _ hr (by omega)).traces hr size s b

theorem infinite_number_traces (hr : 0 < r) (size : 5 ≤ n)
    (i : τ.IsIrreducible) (m : NumberAction τ) (b : Undetected τ) :
    ∃ g : Ordered r n,
      {x : ℂ | ∃ π, SameData τ π ∧ NumberFailure π ∧ character π g = x}.Infinite :=
  (Bands.weighted_faces _ _ hr (by omega)).number_traces hr size i m b

theorem number_pentagon_iff (hr : 0 < r) : PentagonTests r ↔ NumberPentagon r :=
  AlgebraicPoints.number_pentagon_iff hr

theorem remaining_numbers_iff (hr : 3 ≤ r) :
    (∀ n, 6 ≤ n → RemainingBoundary n r) ↔ (∀ n, 6 ≤ n → NumberBoundary n r) :=
  Blocks.remaining_numbers_iff hr

theorem remaining_discrete_iff (hr : 3 ≤ r) :
    (∀ n, 6 ≤ n → RemainingBoundary n r) ↔ ∀ n, 6 ≤ n → FiniteFaceTraces n r :=
  Association.remaining_discrete_iff hr fun _ _ => Bands.weighted_faces _ _ (by omega) (by omega)

theorem ordered_discrete_iff (hr : 0 < r) :
    (∀ n, OrderedBoundaryAt n r) ↔ ∀ n, 5 ≤ n → FiniteFaceTraces n r :=
  Association.ordered_discrete_iff hr fun _ _ => Bands.weighted_faces _ _ hr (by omega)

open Lean in
run_cmd do
  for name in [``Gln.infinite_fan_traces, ``Gln.infinite_face_traces, ``Gln.infinite_number_traces,
      ``Gln.number_pentagon_iff, ``Gln.remaining_numbers_iff, ``Gln.remaining_discrete_iff,
      ``Gln.ordered_discrete_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
