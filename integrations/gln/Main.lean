/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:50:48 +08:00
-/
import integrations.gln.DegreeCurves
import AnabelianGeometry.Foundations.GaloisRepresentations.Purity.MainTheorems
import papers.P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility.Main
import Lean.Util.CollectAxioms

/-! # The function-field input for Frobenius divisibility

This optional build uses the proof of LC and Chebotarev from
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.
The remaining hypotheses for the configuration spaces are explicit
in Gln.PeriodicInput.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion
open PadicSections.G.PurityGeneralLinear

/-- Curve estimates from the proof of the function-field correspondence. -/
theorem curveTheorems : CurveTheorems :=
  ⟨purityMain_wd,purityMain_kf,purityMain_LC,purityMain_k0,purityMain_W2,
    tf_holds₃,ec_holds₂,⟨wy_holds₂,ws_holds₂⟩⟩

/-- Apply the full function-field theorem, including purity and companions. -/
theorem function_field_roots {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hK : PadicSections.B.IsFunField k K)
    (hp : (p : k) ≠ 0) (hl : (ℓ : k) ≠ 0) : (places k K).RootTransfer p ℓ :=
  root_transfer_of_LC purityMain_LC hK hp hl

section

variable {G B V : Type} [Group G] [Group.FG G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {s : G →* B}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {X : FrobeniusPoints A.Total} {π : Representation ℂ A.Total V}
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

/-- A common number field, from the curve geometry and the source system. -/
theorem trace_field (d : DenseRange s) (curves : ThroughCurves X.forward p ℓ)
    (cover : X.Exhaustive) (bounded : DegreeCurves X p)
    (c : PlaceContinuous κ.toRingHom π) (ir : π.IsIrreducible) (det : determinantFinite π)
    (ι : ℂ ≃+* PadicAlgCl ℓ) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ x ∈ X.forward, character π x ∈ E := by
  have cc := curves.enough purityMain_LC X.powers
  exact FrobeniusPoints.trace_field cover (cc.absolute d c ir det ι)
    (bounded.estimates curveTheorems cc.dense cover c ir det).determined

/-- In the tests for a special fiber, replace the congruence condition
by a tower of curve lifts and a linear bound on genus and punctures. -/
theorem tests_of_curves [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    (d : DenseRange s) (curves : ThroughCurves X.forward p ℓ) (cover : X.Exhaustive)
    (bounded : DegreeCurves X p)
    (towers : ∀ ρ : Representation ℂ A.Total V, PlaceContinuous κ.toRingHom ρ →
      ρ.IsIrreducible → determinantFinite ρ →
      FiberTower (A := ProfiniteGrp.of A.Total) ι.toRingHom X.forward ρ)
    (source : X.Weights V A.embed κ) (target : X.Weights V A.embed ι) :
    Tests V κ ι A X :=
  curveTheorems.tests d curves cover bounded towers source target

end

theorem configuration (h : PeriodicInput) : Sphere.ConfigurationIntegrality :=
  Sphere.configuration_of_finite_fields (periodic_of_LC purityMain_LC h)

theorem theorem11_of_periodic_input (arithmetic : PeriodicInput) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  Palcoux.theorem11_standard_of_finite_fields (periodic_of_LC purityMain_LC arithmetic)
    three sec inj

open Lean in
run_cmd do
  for name in [``purityMain_LC, ``TestCurve.dense, ``function_field_roots, ``configuration,
      ``LocalFactors.rank, ``LocalFactors.dimensions, ``LocalFactors.preserve,
      ``LocalFactors.inertia, ``LocalFactors.transfer_rank, ``FiniteTame.wild,
      ``ZetaBound.of_genus, ``curveTheorems, ``trace_field, ``tests_of_curves,
      ``theorem11_of_periodic_input] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
