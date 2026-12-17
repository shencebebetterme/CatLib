/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:54:11 +08:00
-/
import CatLib.AlgebraicGeometry.FiniteRange

open CatLib

universe u v

-- The specialization field can depend on f, even when k is algebraically closed.
example {k : Type u} [Field k] [CharZero k] {I : Type v}
    (f : I → k) (hf : Set.Infinite (Set.range f)) :
    ∃ (K : Type (max u v)) (_ : Field K) (_ : Algebra k K)
      (σ : (I → k) →ₐ[k] K) (d : (I → k) →ₗ[k] K),
      (∀ a b, d (a * b) = σ a * d b + σ b * d a) ∧ d f ≠ 0 :=
  exists_derivation_of_infinite_range f hf

#print axioms exists_transcendental_specialization
#print axioms formallySmooth_of_charZero
#print axioms exists_derivation_of_transcendental
#print axioms exists_derivation_of_infinite_range
