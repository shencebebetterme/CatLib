/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:21:44 +08:00
-/
import CatLib.RepresentationTheory.PartitionDiagram.Semisimple
import CatLib.RepresentationTheory.PartitionDiagram.Nonabelian

open CategoryTheory Limits CatLib CatLib.PartitionDiagram

variable {k : Type} [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (n:k))

include ht in
example :
    letI := genericAbelian ht
    IsTensorCategory k (DeligneRep t) ∧ (∀ X : DeligneRep t, IsFiniteSemisimple X) ∧
      ∀ X : DeligneRep t, Indecomposable X → Simple X :=
  ⟨generic_tensor ht, generic_semisimple ht, fun _ => simple_of_indecomposable ht⟩

example : Nonempty (Abelian (DeligneRep (-1 : k))) := by
  apply (abelian_iff _).mpr
  intro n e
  have h : (n : k) + 1 = 0 := by rw [← e, neg_add_cancel]
  have hn : ((n+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact hn (by rw [Nat.cast_succ]; exact h)

#print axioms abelian_iff

#print axioms exactColorings
#print axioms close_probe
#print axioms close_cyclic
#print axioms close_nondegenerate
#print axioms factor_diagram
#print axioms regular_group_algebra
#print axioms regular_new
#print axioms pair_from_retract
#print axioms pair_to_retract
#print axioms iso_of_nonzero
#print axioms indecomposable_induction
#print axioms exists_pivot
#print axioms inner_inverse
#print axioms SchurOnIndecomposables.abelian
#print axioms rowPairing
#print axioms genericAbelian
#print axioms simple_of_indecomposable
#print axioms generic_semisimple
#print axioms generic_tensor
