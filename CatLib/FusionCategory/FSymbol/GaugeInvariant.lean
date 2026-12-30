/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:48:51 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Basic

/-! # Gauge-invariant parameters of associator families

A left inverse to an associator family that is constant along gauge
orbits distinguishes all its members up to arbitrary gauge. Neither
normalization nor the pentagon equations are needed for this test.
-/

@[expose] public section
namespace FSymbol

variable {S k I : Type*} [Monoid k]

/-- Two members of a family detected by a gauge invariant are gauge
equivalent exactly when their parameters agree. -/
theorem gauge_iff_of_invariant {symbol : I → S → S → S → S → S → S → k}
    {phase : (S → S → S → S → S → S → k) → I}
    (invariant : ∀ F g, phase (gauge g F) = phase F)
    (read : ∀ z, phase (symbol z) = z) {z w : I} :
    (∃ g, gauge g (symbol z) = symbol w) ↔ z = w := by
  constructor
  · rintro ⟨g,e⟩
    have h := invariant (symbol z) g
    rwa [e, read, read, eq_comm] at h
  · rintro rfl
    exact ⟨1,by funext a b c t x y; simp [gauge]⟩

end FSymbol
