/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:30:46 +08:00
-/
import CatLib.NumberTheory.UnitDependence

/-! # A proper equation on a strictly smaller set of indices -/

open CatLib.UnitEquation
variable {K I : Type*} [Field K] {G : Subgroup Kˣ}

example (s : Finset I) (b : I → K) (x : I → G) {i : I}
    (hi : i ∈ s) (hb : b i ≠ 0) (hz : ∑ j ∈ s, b j * value x j = 0) :
    ∃ t : Finset I, t.card < s.card ∧ t.Nonempty ∧
      Proper t (fun j => -b j / b i) (fun j => x j / x i) := by
  obtain ⟨t, ht, hnot, hne, hp⟩ := exists_ratio_equation_at s b x hi hb hz
  exact ⟨t, Finset.card_lt_card ⟨ht, fun h => hnot (h hi)⟩, hne, hp⟩

example (s : Finset I) (b : I → K) (x : I → G)
    (hb : ∃ i ∈ s, b i ≠ 0) (hz : ∑ i ∈ s, b i * value x i = 0) :
    ∃ i ∈ s, ∃ t : Finset I, t ⊆ s ∧ i ∉ t ∧ t.Nonempty ∧
      Proper t (fun j => -b j / b i) (fun j => x j / x i) :=
  exists_ratio_equation s b x hb hz

#print axioms exists_proper_subsum
#print axioms ratio_sum
#print axioms exists_ratio_equation_at
#print axioms exists_ratio_equation
