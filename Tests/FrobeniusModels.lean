/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:40:06 +08:00
-/
import CatLib.FusionCategory.Frobenius.ArithmeticSquare
import CatLib.FusionCategory.Frobenius.CyclotomicFrobenius
import Lean.Util.CollectAxioms

/-! Regression tests for prime-to-p quotients, wild inertia and arithmetic actions. -/

open CatLib.Frobenius.External.Companion

variable {p n : ℕ} {G : Type} [Group G] {S : Set G}

example (hp : p.Prime) : ∃ τ : ℂ ≃+* ℂ, ∀ m : ℕ, 0 < m → ¬ p ∣ m →
    ∀ z : ℂ, z^m = 1 → τ z = z^p :=
  cyclotomic_frobenius hp

example (hp : p.Prime) (r : ℕ) (φ : primeCompletion G p ≃ₜ* primeCompletion G p)
    (f : MeridianAction φ (mark G p '' S) (p^n)) :
    ∃ ψ : primePowerGroup S r p ≃ₜ* primePowerGroup S r p,
      ∃ s : primeCompletion G p →* primePowerGroup S r p,
        (∀ g, s (mark G p g) = markPower S r p g) ∧
        ∀ e, ∀ x, s (frobeniusPower φ e x) = frobeniusPower ψ e (s x) := by
  obtain ⟨s,c,u,t,k⟩ := primePowerQuotient hp S r
  obtain ⟨ψ,h⟩ := k.descend c u (primeToGroup_away hp) f
  exact ⟨ψ,s,t,commute_power (fun x => (h x).symm)⟩

open Lean in
run_cmd do
  for name in [``TameKernel.vanish, ``onCovers_iff, ``Primary.lift, ``TameKernel.postcompose,
      ``quotient_disconnected, ``primeToMap_covers, ``primeToGroup_away, ``Away.of_order,
      ``Away.order, ``Away.factor, ``primeSphere, ``primePowerQuotient, ``PowerKernel.descend,
      ``MeridianAction.iterate, ``ArithmeticAction.square, ``ArithmeticAction.induced_lift,
      ``ArithmeticAction.peripheral, ``cyclotomic_frobenius] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
