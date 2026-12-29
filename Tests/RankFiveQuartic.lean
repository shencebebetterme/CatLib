/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:53 +08:00
-/
module

public import CatLib.Classification.RankFive.Quartic

/-! # The four-element orbit obstruction, with and without an involutive image -/

@[expose] public section
open CatLib.RankFive

variable {m : DescentMatrix} (M : OrdinaryMatrix m)
  (fixed : ∀ σ, m.π σ 4 = 4) (full : ∀ i, i ≠ 4 → ∃ σ, m.π σ 0 = i)

include M fixed full in
example (two : ∀ σ, m.π σ (m.π σ 0) = 0) : False :=
  M.no_four_orbit fixed full (fun σ h => (h (two σ)).elim)

include M fixed full in
example (bound : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ), m.π σ (m.π σ 0) ≠ 0 →
    (m.x 0 - m.x (m.π σ (m.π σ 0)))^2 +
    (m.x (m.π σ 0) - m.x (m.π σ (m.π σ (m.π σ 0))))^2 ≤ 2 / 15) : False :=
  M.no_four_orbit fixed full bound

#print axioms OrdinaryMatrix.cyclic_data
#print axioms OrdinaryMatrix.dim_lower_of_sign
#print axioms OrdinaryMatrix.quartic_bounds
#print axioms OrdinaryMatrix.no_four_orbit
