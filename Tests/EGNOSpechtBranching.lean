/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:47:05 +08:00
-/
import CatLib.RepresentationTheory.SpechtPadded
import CatLib.RepresentationTheory.SpechtOccurrence

open CatLib CatLib.Specht CatLib.PartitionDiagram CategoryTheory
open scoped Classical

variable (k : Type) [Field k] [CharZero k] {n r : ℕ}

example (p : Nat.Partition n) (q : Nat.Partition r) (h : joint k p q ≠ 0) : depth p ≤ r :=
  joint_ne_zero_le h

example (p : Nat.Partition n) (q : Nat.Partition (depth p)) :
    Module.finrank k (LinearMap.range (joint k p q)) = if q = tail p then 1 else 0 :=
  joint_rank k p q

example (q : Nat.Partition r) (h : r + firstRow q ≤ n) :
    Module.finrank k (LinearMap.range (joint k (pad n q h) q)) = 1 := by
  rw [joint_pad_rank,ite_eq_left rfl]

example (p : Nat.Partition n) :
    IsLeast {s : ℕ | ∃ f : representation k p ⟶ FDRep.of (colorAction k n (Fin s)), f ≠ 0}
      (depth p) := by
  refine ⟨colors_occurs k p,?_⟩
  rintro s ⟨f,hf⟩
  exact le_of_not_gt fun h => hf (colors_vanish k p h f)

#print axioms depthTailEquiv
#print axioms pad_depth
#print axioms pad_tail
#print axioms joint_idem
#print axioms joint_ne_zero_le
#print axioms Alternating.harmonic
#print axioms determined_by_lower_words
#print axioms bottomMap_places
#print axioms rows_left
#print axioms bottomVector_column
#print axioms normalize_reverse
#print axioms joint_corner
#print axioms jointRestriction_injective
#print axioms joint_ne_zero_tail
#print axioms joint_ne_zero_iff
#print axioms joint_rank
#print axioms joint_pad_rank
#print axioms joint_pad_ne_zero
#print axioms isLeast_occurrence
#print axioms image_fixed
#print axioms image_ne_zero
#print axioms colors_vanish
#print axioms colors_occurs
#print axioms tail_of_fixed
