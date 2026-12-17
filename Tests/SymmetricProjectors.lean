/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:56:15 +08:00
-/
import CatLib.CategoryTheory.Linear.SymmetrizerOpposite
import CatLib.FusionCategory.Symmetric.PowerVanishing
import CatLib.RingTheory.CountableSpecialization
import Mathlib.Analysis.Real.Cardinality

/-! # Symmetric summands and scalar specialization -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

example (p : IsPositiveSymmetric C) (X : C) (hx : ¬ Limits.IsZero X) (n : ℕ) :
    symmetrizer ℂ X n ≠ 0 :=
  p.symmetrizer_ne_zero X hx n

example (p : IsPositiveSymmetric C) (X : C) {d n : ℕ}
    (hd : symmetricDimension ℂ X = d) (hn : d < n) :
    antisymmetrizer ℂ X n = 0 :=
  p.antisymmetrizer_eq_zero X hd hn

example {R : Type*} [CommRing R] [Algebra ℂ R] {s : Set R} (hs : s.Countable)
    (gen : Algebra.adjoin ℂ s = ⊤) {x : R} (hx : ¬ IsNilpotent x) :
    ∃ χ : R →ₐ[ℂ] ℂ, χ x ≠ 0 :=
  by
    have : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp
      (Cardinal.aleph0_lt_mk.trans_le (Cardinal.mk_le_of_injective Complex.ofReal_injective))
    exact exists_character_away hs gen hx

#print axioms InvolutiveCrossing.sum_opposite
#print axioms InvolutiveCrossing.fixed_projector
#print axioms InvolutiveCrossing.projector_comp
#print axioms IsPositiveSymmetric.trace_idempotent_eq_zero_iff
#print axioms IsPositiveSymmetric.antisymmetrizer_eq_zero
#print axioms IsPositiveSymmetric.symmetrizer_ne_zero
#print axioms isAlgebraic_of_rank_le_aleph0
#print axioms exists_character_away
#print axioms exists_character_adjoin
