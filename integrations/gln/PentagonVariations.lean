/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:17:30 +08:00
-/
import integrations.gln.NumberFields
import CatLib.FusionCategory.Frobenius.PentagonTraceCriterion
import Lean.Util.CollectAxioms

/-! # Discreteness and compatibility for arbitrary five-point systems

Any failure would give infinitely many traces at a fixed word, even with
the matrix algebra and the conjugacy classes of all interval twists fixed.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Sphere Growth Growth.Association External Hodge AlgebraicPoints

variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem infinite_edge_traces (hr : 0 < r) {A : Representation ℂ (Ordered r 5) V}
    (s : A.IsSemisimpleRepresentation) (m : NumberAction A) (h : ¬ EdgeSemisimple A Five.chart) :
    ∃ g, (Move.values A g).Infinite :=
  Move.infinite_edges (Gln.uniform_ordered _ hr) hr s m h

theorem infinite_pentagon_traces (hr : 0 < r) (d : Weighted.Sample r V)
    (m : NumberAction d.ρ) (h : ¬ d.InSpan) : ∃ g, (Move.values d.ρ g).Infinite :=
  Move.infinite_samples (Gln.uniform_ordered _ hr) hr d m h

theorem pentagon_discrete_iff (hr : 0 < r) :
    PentagonTests r ↔ Move.FinitePentagonTraces r :=
  Move.finite_iff (Gln.uniform_ordered _ hr) hr

open Lean in
run_cmd do
  for name in [``Gln.infinite_edge_traces, ``Gln.infinite_pentagon_traces, ``Gln.pentagon_discrete_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
