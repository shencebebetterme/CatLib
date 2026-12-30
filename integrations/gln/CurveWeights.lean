/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:21:00 +08:00
-/
import integrations.gln.MixedFiber
import integrations.gln.Main

/-! # Curve weight theorems with all function-field results supplied -/

noncomputable section
namespace CatLib.Frobenius.Gln.AffineCurve.Constants
open External.Companion Module

variable {A M V W : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ t : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* A} {C : AffineCurve i p} [T2Space A] [IsTopologicalGroup A]
  [CompactSpace M] [T2Space M] (F : C.Constants) (N : NormalInclusion i)

/-- The weight estimate for ordinary first cohomology uses a bound
at just one good place. -/
theorem weight_bound (hp : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    {R : ℝ} (hr : 0 ≤ R) (bound : C.Bounded ρ R)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))] :
    ∀ z ∈ (C.h1 N c F).charpoly.roots, Nat.card C.k * ‖z‖ ^ 2 ≤ R ^ 2 :=
  F.mixed_bound N curveTheorems hp c e hr bound

/-- For pure systems one can separate the entire spectra. -/
theorem spectra (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (d : PlaceContinuous ι.toRingHom τ) (f : FiniteCoefficients ι τ)
    (a : C.Pure ρ) (b : C.Pure τ) (h : C.Matches ρ τ)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ i))]
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ i))] :
    (C.h0 N ρ F).charpoly = (C.h0 N τ F).charpoly ∧
      (C.h1 N c F).charpoly = (C.h1 N d F).charpoly :=
  F.pure_comparison N curveTheorems hp ht c e d f a b h

/-- For mixed systems compare the top part of the invariant spectrum. -/
theorem leading (hp : ℓ ≠ p) (ht : t ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (d : PlaceContinuous ι.toRingHom τ) (f : FiniteCoefficients ι τ)
    {R : ℝ} (hr : 0 < R) (a : C.Bounded ρ R) (b : C.Bounded τ R) (h : C.Matches ρ τ) :
    (C.h0 N ρ F).charpoly.roots.filter (fun z => R ≤ ‖z‖) =
      (C.h0 N τ F).charpoly.roots.filter (fun z => R ≤ ‖z‖) :=
  F.leading_comparison N curveTheorems hp ht c e d f hr a b h

open Lean in
run_cmd do
  for name in [``zeta, ``CurveTheorems.mixed_bounds, ``weight_bound, ``spectra, ``leading] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.AffineCurve.Constants
