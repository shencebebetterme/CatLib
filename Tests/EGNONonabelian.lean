/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:59:55 +08:00
-/
import CatLib.RepresentationTheory.PartitionDiagram.Nonabelian

open CatLib CategoryTheory Limits PartitionDiagram

variable (k : Type) [Field k]

example (n : ℕ) : ¬ Nonempty (Abelian (DeligneRep (n : k))) := not_abelian k n

-- The zero parameter is included, with a one-point output.
example : ¬ HasCokernel ((rows (0 : k)).map (X := empty (0 : k))
    (Y := ⟨Fin 1⟩) (orbit k ⊥)) := by
  let P (t : k) := ¬ HasCokernel ((rows t).map (X := empty t) (Y := ⟨Fin 1⟩) (orbit k ⊥))
  have h : P ((0 : ℕ) : k) :=
    no_cokernel (k := k) 0 ⟨Fin 1⟩ (by change 0 < Fintype.card (Fin 1); simp)
  rw [Nat.cast_zero] at h
  exact h

#print axioms exists_avoids
#print axioms fixed_isolated
#print axioms trace_short_row
#print axioms trace_long_cycle
#print axioms trace_sub_of_rank_one_quotient
#print axioms discrete_pairing
#print axioms trace_cokernel_empty
#print axioms trace_cokernel_cycle
#print axioms no_cokernel
#print axioms not_abelian
