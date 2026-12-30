/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:40:20 +08:00
-/
import CatLib.FusionCategory.Frobenius.FrobeniusPeriod
import Lean.Util.CollectAxioms

/-! Regression checks for the arithmetic descent of rigid representations. -/

open CatLib.Frobenius CatLib.Frobenius.External.Companion Module

variable {G V : Type} [Group G] [Group.FG G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {S : Set G} {r p : ℕ} [Fact p.Prime]

example (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl p) (good : GoodPrime V S r p)
    (σ : Representation ℂ G V) (h : Admissible S r σ)
    (φ : geometric S r ≃ₜ* geometric S r) :
    ∃ τ : Representation ℂ (geometric S r) V, pull τ (project S r) = σ ∧
      ∃ u : (End ℂ V)ˣ, LinearMap.det u.val = 1 ∧ ∀ a,
        u.val * τ a = τ (φ^[period V S r] a) * u.val := by
  obtain ⟨τ,c,e⟩ := good.geometric hr κ h
  exact ⟨τ,e,by simpa only [frobeniusPower_apply] using frobenius_intertwiner hr φ c⟩

open Lean in
run_cmd do
  for name in [``extend_bounded, ``GoodPrime.geometric, ``extend_cocycle,
      ``parabolic_iff_continuous, ``frobenius_intertwiner] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
