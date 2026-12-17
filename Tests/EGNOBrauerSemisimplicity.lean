/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:24:59 +08:00
-/
import CatLib.RepresentationTheory.OrientedBrauer.Semisimple

open CatLib CategoryTheory CatLib.OrientedBrauer

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {t : k}

example (ht : ∀ n : ℤ, t ≠ (n:k)) :
    letI := genericAbelian (σ := none) (.inl rfl) ht
    IsTensorCategory k (DeligneGL t) ∧ ∀ V : DeligneGL t, IsFiniteSemisimple V :=
  gl_generic ht

example (ht : ∀ n : ℤ, t ≠ (n:k)) :
    letI := genericAbelian (σ := some 1) (.inr (.inl rfl)) ht
    IsTensorCategory k (DeligneO t) ∧ ∀ V : DeligneO t, IsFiniteSemisimple V :=
  orthogonal_generic ht

example (ht : ∀ n : ℤ, t ≠ (n:k)) :
    letI := genericAbelian (σ := some (-1)) (.inr (.inr rfl)) ht
    IsTensorCategory k (DeligneSp t) ∧ ∀ V : DeligneSp t, IsFiniteSemisimple V :=
  symplectic_generic ht

example (z : ℤ) : ¬ NondegenerateTrace (z:k) none :=
  fun h => (trace_nondegenerate_iff (.inl rfl)).mp h z rfl

#print axioms JucysMurphy.eigenvalue_int
#print axioms exchangeSum_eigenvalue
#print axioms slotSum_matching
#print axioms casimir_killsCup
#print axioms casimir_scalar
#print axioms join_zero
#print axioms cross_eigenvalue
#print axioms invariant_pairing
#print axioms trace_detects
#print axioms shuffle_finite
#print axioms shuffle_group
#print axioms regular_new
#print axioms schur_of_trace
#print axioms generic_schur
#print axioms genericAbelian
#print axioms generic_simple
#print axioms generic_semisimple
#print axioms generic_tensor
#print axioms gl_generic
#print axioms orthogonal_generic
#print axioms symplectic_generic
#print axioms OrientedBrauer.abelian_iff
#print axioms trace_nondegenerate_iff
