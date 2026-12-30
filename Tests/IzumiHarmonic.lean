/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:31:21 +08:00
-/
import CatLib.Classification.RankFive.Izumi.Harmonic

/-! # Orthogonal conjugacy on the two-copy space -/

open CatLib.IzumiXu.Harmonic Matrix

example {U : Mat} (q : U * Uᵀ = 1) :
    Preserves U 1 ↔ Sine U := harmonic_iff q

example (n : ℕ) : Preserves quarter n := quarter_symmetry.2 n

example {U : Mat} (q : U * Uᵀ = 1) (p : Preserves U 1)
    (s : ∃ a : ℂ, (U * exchange) ^ 2 = a • (1 : Mat)) :
    ∃ V : Mat, V * Vᵀ = 1 ∧ (∀ n, Preserves V n) ∧ U * exchange * V = V * exchange :=
  conjugate q p s

#print axioms CatLib.IzumiXu.Harmonic.form
#print axioms CatLib.IzumiXu.Harmonic.conjugate
