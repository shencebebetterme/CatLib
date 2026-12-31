/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:58:21 +08:00
-/
import CatLib.FusionCategory.Frobenius.FormalCharts
import CatLib.FusionCategory.Frobenius.SectionCharts
import CatLib.FusionCategory.Frobenius.HomogeneousFractions
import CatLib.FusionCategory.Frobenius.ChartInertia
import CatLib.FusionCategory.Frobenius.WittAtlas
import CatLib.FusionCategory.Frobenius.OpenEtale
import CatLib.FusionCategory.Frobenius.ComplexWitt
import CatLib.FusionCategory.Frobenius.AnalyticMonodromy
import Lean.Util.CollectAxioms

/-! Regression checks for lifting sections of finite covers. -/

open CatLib.Frobenius.External.Companion.Specialization

example {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {I : Type} {f : I → (WittVector p K)ˣ} {U : I → Subring K} {T : I → I → Subring K}
    {d : ℕ} (A : Atlas p WittVector.constantCoeff f U T)
    (s : Split (weights WittVector.constantCoeff f) U T d) {a : K}
    (h : ∀ i, a/(weights WittVector.constantCoeff f i)^d ∈ U i) :
    ∃ y ∈ A.Section d, WittVector.constantCoeff y = a := by
  let _ : CharZero (WittVector p K) := witt_zero
  exact A.lift witt s h

open Lean in
run_cmd do
  for name in [``Expanded.mul, ``Independent.kill, ``divide_step,
      ``divide_layer, ``levels, ``Levels.invert,
      ``layer_le, ``successive, ``witt, ``witt_zero,
      ``Atlas.lift,
      ``complete_span, ``Coefficients.invariant, ``FixedBase.equality, ``Atlas.local_surj,
      ``two_charts, ``Levels.unit_root, ``Frames.atlas, ``Frames.uniq,
      ``Stable.galois, ``Symmetries.group, ``Symmetries.integral, ``Witt.base,
      ``Frames.local_coord, ``Symmetries.inertia, ``Symmetries.open_free,
      ``FixedBase.open_eq, ``Center.point, ``FreeAction.etale, ``OpenLift.etale,
      ``Witt.geometric, ``Witt.complex, ``Point.change_etale, ``paths_of_cover,
      ``OpenLift.regular, ``Point.Preserves.monodromy] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
