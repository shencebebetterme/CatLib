/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:11:57 +08:00
-/
import integrations.gln.ThreePointFiniteness
import integrations.gln.GaloisDegree
import CatLib.FusionCategory.Frobenius.Deformation.ClosedPointTest

/-! # Detecting the unrestricted ordered tests at closed points

The GLN function-field Chebotarev theorem supplies the density statement.
Only the conditional results below use an assumption on the geometric
Frobenius traces of higher-rank positive-characteristic systems.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G
open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open PadicSections.G.PurityGeneralLinear HE HR FunctionFieldLanglands
open RatFuncValuations RatFuncLinearPrimes
open Deformation Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem point_density (k : Type) [Field k] [Finite k] : PointDensity k := by
  intro S f
  obtain ⟨p,cp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have h : B.IsFunField k (RatFunc k) := RatFuncLinearPrimes.isFunField
  let Z := (fun v : P k (RatFunc k) => v.val) ⁻¹' S
  have t : Z.Finite := f.preimage Subtype.val_injective.injOn
  apply dense_setOf_of_forall_frobAt h Z t
  intro v hv w e g a
  have q := card_at (t := p) h (v := v) e
  have y := q
  rw [e] at y
  refine ⟨v.val,hv,v.deg,⟨v.property.2,B2.one_le_place_degree inferInstance h v,
    y,w,e,a.1,?_⟩,fun z => constants_at h e a _ (Tripod.finite_scalar (p := p) z)⟩
  rw [← q]
  exact a.2

theorem simple_of_points (d : ClosedPointTraces) : SimpleTraces := by
  intro ℓ _ h N
  obtain ⟨p,b,w,e⟩ := d ℓ h N
  exact ⟨p,b,w,e.simple (fun k _ _ _ => point_density k)⟩

open External

theorem all_lengths_of_points (d : ClosedPointTraces) {r : ℕ} (hr : 0 < r) : AllLengths r :=
  all_lengths_of_simple_traces (simple_of_points d) hr

theorem ordered_of_points (d : ClosedPointTraces) : OrderedForms ∧ OrderedBoundary :=
  ordered_of_simple_traces (simple_of_points d)

open Lean in
run_cmd do
  for name in [``Gln.point_density, ``Gln.simple_of_points, ``Gln.all_lengths_of_points,
      ``Gln.ordered_of_points] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
