/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:48:23 +08:00
-/
import integrations.gln.RelativeComparison
import integrations.gln.FieldInvariants

/-! # Rigidity comparison by induction on the polynomial field

Neither tower nor a specialization map for a compactification is
needed for the field comparison. The only use of the ordered tower
in the final theorem is to lift the congruences of the companion.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion External.Companion.Affine
open ColoredCoordinates ColoredBraid Sphere

theorem fieldComparison : FieldComparison := by
  intro k J _ _ _ p ℓ t _ _ _ _ hp hl κ ι b nb
  exact Relative.Comparison.compares (κ := κ) (ι := ι)
    (Relative.Lines.induction t hl (Relative.lines hp hl) (Relative.fixed hp hl) J) b nb

theorem TameConfigurations.rigid (h : TameConfigurations) : PeriodicRigid :=
  h.periodic fieldComparison

theorem theorem11_of_tame_configurations (arithmetic : TameConfigurations)
    (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_tame_charts fieldComparison arithmetic three sec inj

open Lean in
run_cmd do
  for name in [``Relative.Projection.finite_cycles, ``Relative.Projection.zero_trace, ``Relative.Projection.good_fiber,
      ``Relative.Projection.formula, ``Relative.Formula.images, ``Relative.Images.compare,
      ``Relative.lines, ``fieldComparison, ``theorem11_of_tame_configurations] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
