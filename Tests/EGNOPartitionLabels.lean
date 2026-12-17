/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:34:04 +08:00
-/
import CatLib.RepresentationTheory.PartitionDiagram.Classification
import CatLib.RepresentationTheory.PartitionDiagram.Semisimple

open CatLib CategoryTheory PartitionDiagram

variable {k : Type} [Field k] [CharZero k]

noncomputable example [IsAlgClosed k] (t : k) :
    (Σ n : ℕ, Nat.Partition n) ≃ IndecomposableClass (DeligneRep t) :=
  classification t

example (t : k) (ht : ∀ n : ℕ, t ≠ (n:k)) {n : ℕ} (p : Nat.Partition n) :
    letI := genericAbelian ht
    Simple (labeled t p) :=
  simple_of_indecomposable ht (labeled_indecomposable t p)

example (m n : ℕ) (p : Nat.Partition m) (q : Nat.Partition n)
    (e : labeled (0 : k) p ≅ labeled 0 q) : m = n :=
  ((labeled_shape _ p).of_iso e).size (labeled_shape _ q)

#print axioms local_end_of_indecomposable
#print axioms retract_of_sum
#print axioms permutation_factors
#print axioms symbol_comp
#print axioms symbol_short
#print axioms symbol_permMap
#print axioms minimal_row
#print axioms symbol_ne_zero
#print axioms minimal_of_symbol_ne_zero
#print axioms realize_symbol
#print axioms iso_of_equal_symbol
#print axioms exists_of_shape
#print axioms shape_of_indecomposable
#print axioms HasShape.unique
#print axioms iso_of_shape
#print axioms labeled_indecomposable
#print axioms classification
#print axioms classification_apply
