/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:54:26 +08:00
-/
import integrations.gln.CurveTrace
import AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Main
import Lean.Util.CollectAxioms

/-! # The affine trace formula with the theorem from gln supplied -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory

namespace AffineCurve
variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
  [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
  {i : M →* A} (C : AffineCurve i p)

theorem power_trace (hp : ℓ ≠ p) (N : NormalInclusion i)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (F : C.Constants) (n : ℕ) (hn : 1 ≤ n) :
    C.pointSum (fun g => character ρ g⁻¹) (F.r*n) =
      F.r * ((p : ℂ) ^ F.r) ^ n *
        (LinearMap.trace ℂ _ (((N.coefficients ρ).h0 (C.map F.lift)) ^ n) -
         LinearMap.trace ℂ _ (((N.coefficients ρ).h1
          (κ := κ.toRingHom) (c.comp N.continuous) (C.map F.lift)) ^ n)) :=
  C.power_trace_of_TM cocycleTrace_holds hp N c e F n hn

end AffineCurve

open Lean in
run_cmd do
  for name in [``cocycleTrace_holds, ``AffineCurve.equiv, ``AffineCurve.intertwine,
      ``AffineCurve.frobenius, ``AffineCurve.power_trace] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
