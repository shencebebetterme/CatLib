/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:45:23 +08:00
-/
module

import CatLib.RepresentationTheory.PartitionDiagram.SimpleImages

open CategoryTheory CatLib CatLib.PartitionDiagram
variable (k : Type) [Field k] [CharZero k] (n : ℕ)

example (V : FDRep k (Equiv.Perm (Fin n))) [Simple V] :
    ∃ X : DeligneRep (n:k), Indecomposable X ∧ Nonempty ((interpolate k n).obj X ≅ V) :=
  exists_survivor k n V

example (X : DeligneRep (n:k)) (h : Indecomposable X) :
    Simple ((interpolate k n).obj X) ∨ Limits.IsZero ((interpolate k n).obj X) :=
  interpolate_simple_or_zero k n h

example : (interpolate k n).EssSurj := inferInstance

#print axioms exists_regular_power
#print axioms lift_idempotent
#print axioms lift_retract
#print axioms image_simple_or_zero
#print axioms iso_of_image_iso
#print axioms exists_indecomposable_over_simple
#print axioms interpolate_simple_or_zero
#print axioms interpolate_injective
#print axioms interpolateRow
#print axioms exists_survivor
#print axioms interpolate_essSurj
