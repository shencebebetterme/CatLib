/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:21:03 +08:00
-/
module

import CatLib.RepresentationTheory.PartitionDiagram.DeligneRep
import CatLib.RepresentationTheory.PartitionDiagram.Symmetry

noncomputable section
open CategoryTheory CatLib.PartitionDiagram

variable (k : Type) [Field k] (n : ℕ)

example (t : k) : SymmetricCategory (Row t) := inferInstance
example : (interpolate k n).Full := inferInstance
example : (interpolate k n).Additive := inferInstance

example : ¬ (interpolate k n).Faithful := interpolate_not_faithful k n

example {X Y : Row (n:k)} (P : Setoid (X ⊕ Y)) (h : n < Nat.card (Quotient P)) :
    (orbit k P : X ⟶ Y) ≠ 0 ∧ (specialize k n).map (X := X) (Y := Y) (orbit k P) = 0 :=
  ⟨orbit_ne_zero k P, (specialize_orbit_zero_iff k n P).mpr h⟩

#print axioms weighted_injective
#print axioms CatLib.PartitionDiagram.assoc
#print axioms glue_assoc
#print axioms parallel_comp
#print axioms juxtapose_comp
#print axioms cross_natural
#print axioms ker_eq_iff_perm
#print axioms pattern_injective
#print axioms evaluate_injective
#print axioms exists_evaluate
#print axioms specialize_orbit_zero_iff
#print axioms interpolate_additive
#print axioms interpolate_full
#print axioms interpolate_not_faithful
