/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:54:16 +08:00
-/
module

public import CatLib.GroupTheory.ParityCocycle
public import CatLib.Models.GradedVec.Twist

/-! # Parity-graded vector spaces with the sign associator -/

@[expose] public section

namespace CatLib.GradedVec

/-- Over a field `k`, the sign associator acts by minus one on three odd degrees. -/
abbrev paritySign (k : Type*) [Field k] : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
    Multiplicative (ZMod 2) → kˣ := parityAssociator (-1 : kˣ)

/-- The sign squares to one, so the parity associator satisfies the pentagon. -/
theorem paritySign_isCocycle (k : Type*) [Field k] : IsAssociatorCocycle (paritySign k) :=
  parityAssociator_isCocycle (-1 : kˣ) (by simp)

/-- Finite-dimensional parity-graded vector spaces with the sign associator form a fusion
category over every field. In characteristic two the sign specializes to one. -/
theorem parityTwist_fusion (k : Type) [Field k] :
    IsFusionCategory k (TwistedGradedVec (paritySign k) (paritySign_isCocycle k)) :=
  TwistedGradedVec.fusion _ _

end CatLib.GradedVec
