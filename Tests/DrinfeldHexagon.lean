/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:45:36 +08:00
-/
import CatLib.LieTheory.KZ.HexagonParameter

open CatLib.LieTheory.KZ

example {A : Type*} [Ring A] [Algebra ℂ A]
    {Φ : A → A → PowerSeries A} {μ ν : ℂ} {x y z : A}
    (p : Pentagon Φ) (h : FirstHexagon Φ μ x y z) (k : FirstHexagon Φ ν x y z)
    (xy : y * x ≠ x * y)
    (h₀ : ∀ a b, PowerSeries.coeff 0 (Φ a b) = 1)
    (h₁ : ∀ a b, PowerSeries.coeff 1 (Φ a b) =
      PowerSeries.coeff 1 (Φ a 0) + PowerSeries.coeff 1 (Φ 0 b)) :
    μ = ν ∨ μ = -ν :=
  h.eq_or_eq_neg k xy p h₀ h₁

#print axioms hexagon_parameter_unique
