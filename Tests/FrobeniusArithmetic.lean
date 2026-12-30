/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:58:15 +08:00
-/
import CatLib.FusionCategory.Frobenius.AdicFamily
import Lean.Util.CollectAxioms

/-! Regression checks for the arithmetic part of §4. -/

open CatLib.Frobenius CatLib.Frobenius.External

variable {G : Type} [Group G] [Group.FG G]

example (S : Set G) (r : G → ℕ) (n : ℕ) :
    (rigidCharacters (Fin n → ℂ) S r).Finite :=
  rigidCharacters_finite _ _ _

/-- No relations need be specified when the full cohomology vanishes. -/
example {V T : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : T → Representation ℂ G V)
    (h : ∀ t, Parabolic ∅ (Rep.of ((ρ t).linHom (ρ t)))) :
    (Set.range fun t g => LinearMap.trace ℂ V (ρ t g)).Finite :=
  CharacterFamily.finite_range ρ h (by simp)

example (S : Set G) {r : ℕ} (hr : 0 < r) (n N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧ Companion.GoodPrime (Fin n → ℂ) S r p :=
  Companion.exists_good _ _ hr N

example (h : Sphere.PeriodicCompanions) : Sphere.ConfigurationIntegrality :=
  Sphere.configuration_of_companions h

open Lean in
run_cmd do
  for name in [``rigidCharacters_finite, ``constant_of_derivations, ``Variation.inner,
      ``transcendental_derivation, ``Companion.PointTests.transport, ``Companion.exhaustive,
      ``Companion.above_prime, ``Companion.eventually_good, ``Companion.integral_of_padic,
      ``Sphere.configuration_of_companions] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
