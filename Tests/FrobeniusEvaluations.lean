/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:06:00 +08:00
-/
import CatLib.FusionCategory.Frobenius.EvaluationParameters
import CatLib.FusionCategory.Frobenius.LimitDegrees
import Lean.Util.CollectAxioms

/-! Regression checks for descent of evaluation spaces. -/

open CatLib.Frobenius.External.Companion Evaluation Filter

variable {D B I T K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [Finite I] [Finite B] [Finite D] {p : ℕ} [Fact p.Prime] [CharP K p]

example [Algebra L K] {U : D → Submodule K (I → K)}
    (h : Recovered L p U) : entries U ⊆ Set.range (algebraMap L K) :=
  h.coordinates

example (u : Ultrafilter T) (h : T → K →+* K)
    (A : Subfield (Germ (u : Filter T) K)) (cl : IsAlgClosed A)
    (fix : ∀ x ∈ A, Evaluation.lift h x = x)
    (a : T → B → I → K) (m : ∀ b i, Germ.coeRingHom (u : Filter T) (fun t => a t b i) ∈ A)
    (r : D → B → Fin p → D) :
    ∀ᶠ t in (u : Filter T), ∀ U, Equations p r (a t) U → ∀ d, Preserves (U d) (h t) :=
  uniform_of_parameters A cl fix m r

open Lean in
run_cmd do
  for name in [``Evaluation.Recovered.coordinates, ``Evaluation.closed, ``Evaluation.closed_image,
      ``Evaluation.parameters, ``Evaluation.Equations.limit, ``Evaluation.uniform_of_parameters,
      ``Evaluation.power_expansion, ``Evaluation.Samples.equations, ``Evaluation.control,
      ``Evaluation.Control.simultaneous, ``Evaluation.ready_segment, ``Evaluation.divides_eventually,
      ``Evaluation.unit_multiple] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
