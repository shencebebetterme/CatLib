/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:30:28 +08:00
-/
import CatLib.RepresentationTheory.SpechtCompleteness

open CatLib CategoryTheory Equiv CatLib.Specht
open scoped MonoidAlgebra

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (n : ℕ)

noncomputable example : Nat.Partition n ≃ SimpleClass (FDRep k (Perm (Fin n))) :=
  classification k n

example (a : k[Perm (Fin n)]) (ha : a ≠ 0) :
    ∃ (p : Nat.Partition n) (b c : k[Perm (Fin n)]), projector k p * b * a * c * projector k p ≠ 0 :=
  Specht.complete k ha

#print axioms Tableau.factor
#print axioms Tableau.collision_of_ne
#print axioms Tableau.young_coefficient
#print axioms Tableau.triangular
#print axioms projector_ne_zero
#print axioms projector_idem
#print axioms projector_corner
#print axioms orthogonal
#print axioms simple_space
#print axioms simple_representation
#print axioms card_simple_le
#print axioms classification
#print axioms exists_shape
#print axioms simple_ideal
#print axioms regular_decomposition
#print axioms projector_span
#print axioms compress
#print axioms Specht.complete
