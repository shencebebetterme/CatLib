/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:40:20 +08:00
-/
import CatLib.FusionCategory.Frobenius.ArithmeticDescent
import CatLib.FusionCategory.Frobenius.ReductionDescent
import CatLib.FusionCategory.Frobenius.PowerCharacters
import CatLib.FusionCategory.Frobenius.AdicCohomology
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

example (hr : 0 < r) (n : ℕ) (φ : geometric S r ≃ₜ* geometric S r) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (κ : ℂ ≃+* PadicAlgCl p)
      (A : ArithmeticAction (frobeniusPower φ (period V S r))), n < p ∧
      ∀ π : Representation ℂ G V, Admissible S r π →
        ∃ ρ : Representation ℂ A.Total V, Source (A.embed.comp (project S r)) κ.toRingHom π ρ :=
  simultaneous_descent V S hr n φ

example (hr : 0 < r) (κ : ℂ ≃+* PadicAlgCl p) :
    ∀ᶠ q : ℕ in Filter.atTop, q.Prime → Suitable V S r κ q :=
  eventually_suitable V κ S hr

example {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (κ : ℂ ≃+* PadicAlgCl p) (s : G →* B) (normal : NormalImage s)
    (σ : Representation ℂ B V) (c : PlaceContinuous κ.toRingHom σ) :
    ∃ τ : Representation ℂ B V, (pull τ s).IsSemisimpleRepresentation ∧
      PlaceContinuous κ.toRingHom τ ∧ ∀ x, (τ x).charpoly = (σ x).charpoly := by
  obtain ⟨τ,_,ss,t,e⟩ := geometric_semisimplification normal c
  exact ⟨τ,ss,t,charpoly_of_character e⟩

open Lean in
run_cmd do
  for name in [``extend_bounded, ``GoodPrime.geometric, ``extend_cocycle,
      ``parabolic_iff_continuous, ``frobenius_intertwiner, ``bounded_normalizer,
      ``extend_action, ``simultaneous_descent, ``eventually_suitable, ``Comparison.arithmetic,
      ``geometric_semisimplification, ``charpoly_of_powers, ``inverse_of_charpoly,
      ``finite_det_of_charpoly, ``OnCovers.kernel, ``OnCovers.cocycle,
      ``OnCovers.h1Equiv, ``OnCovers.h1, ``degreeZero_dense] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
