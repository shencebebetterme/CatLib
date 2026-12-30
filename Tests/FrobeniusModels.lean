/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:40:06 +08:00
-/
import CatLib.FusionCategory.Frobenius.BraidQuotient
import CatLib.FusionCategory.Frobenius.ArithmeticCover
import CatLib.FusionCategory.Frobenius.PrimeToInclusion
import CatLib.FusionCategory.Frobenius.CompletedPlace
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

example [Fact p.Prime] : Nonempty (ℂ ≃+* ℂ_[p]) := completed_place p

example [Group.FG G] (M : MarkedFrobenius S n p) (e : ℕ) :
    ∃ (A : M.OpenAction e) (U : M.QuotientAction e),
      FrobeniusMap A.embed U.embed M.projection (M.push A U) ∧
        A.inclusion.Peripheral A.lift (mark G p '' S) (p^e) ∧ M.push A U A.lift = U.lift ∧
        Function.Surjective (M.push A U) ∧
        PowerKernel (M.push A U) (A.embed '' (mark G p '' S)) n := by
  obtain ⟨⟨A⟩,⟨U⟩⟩ := M.actions e
  exact ⟨A,U,M.square A U,M.boundary A,M.push_lift A U,M.push_onto A U,M.push_kernel A U⟩

example {F : Type} [Group F] {e : ℕ} {f : G →* F}
    {M : MarkedFrobenius S n p} {U : M.QuotientAction e} (R : MarkedFrobenius.Labels U f) :
    IsOpenMap R.includeOrdered ∧ Continuous R.includeOrdered ∧ DenseRange R.point :=
  ⟨R.isOpenMap,R.continuous,R.dense⟩

open Lean in
run_cmd do
  for name in [``TameKernel.vanish, ``onCovers_iff, ``Primary.lift, ``TameKernel.postcompose,
      ``quotient_disconnected, ``primeToMap_covers, ``primeToGroup_away, ``Away.of_order,
      ``Away.order, ``Away.factor, ``primeSphere, ``primePowerQuotient, ``PowerKernel.descend,
      ``MeridianAction.iterate, ``ArithmeticAction.square, ``ArithmeticAction.induced_lift,
      ``ArithmeticAction.peripheral, ``cyclotomic_frobenius, ``completed_place,
      ``MarkedFrobenius.exists_of_action, ``MarkedFrobenius.actions, ``MarkedFrobenius.quotient_disks,
      ``mark_square_ne_one, ``prime_braid_nontrivial, ``MarkedFrobenius.push_onto, ``MarkedFrobenius.push_kernel,
      ``MarkedFrobenius.square, ``MarkedFrobenius.boundary, ``MarkedFrobenius.boundary_action,
      ``ArithmeticAction.unique, ``ArithmeticAction.fixed, ``MarkedFrobenius.labels,
      ``MarkedFrobenius.Labels.dense, ``MarkedFrobenius.Labels.contains,
      ``primeTo_inclusion, ``MarkedCover.quotient, ``ArithmeticCover.isOpenMap,
      ``ArithmeticCover.exists_of_inclusion] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
