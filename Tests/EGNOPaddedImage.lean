/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:52:16 +08:00
-/
import CatLib.RepresentationTheory.PartitionDiagram.PaddedImage
import CatLib.RepresentationTheory.OrientedBrauer.MatchingIndependence

open CategoryTheory CategoryTheory.Limits CatLib CatLib.PartitionDiagram

variable (k : Type) [Field k]

example (t : k) (l : List Bool) :
    LinearIndependent k (OrientedBrauer.Matching.value t none (l := l)) :=
  OrientedBrauer.Matching.value_linearIndependent t none l (by simp)

variable [CharZero k] [IsAlgClosed k] (n : ℕ) {r : ℕ}

example (q : Nat.Partition r) (h : r + Specht.firstRow q ≤ n) :
    Nonempty ((interpolate k n).obj (labeled (n:k) q) ≅
      Specht.representation k (Specht.pad n q h)) :=
  interpolate_pad k n q h

example (q : Nat.Partition r) :
    IsZero ((interpolate k n).obj (labeled (n:k) q)) ↔ n < r + Specht.firstRow q :=
  interpolate_zero_iff k n q

#print axioms specializeLinear
#print axioms interpolateLinear
#print axioms interpolateRow_natural
#print axioms symbol_on_first_row
#print axioms interpolate_places
#print axioms IsFiniteSemisimple.retract_of_simple
#print axioms vanish_below_depth
#print axioms retract_at_depth
#print axioms size_of_image
#print axioms shape_of_image
#print axioms interpolate_tail
#print axioms interpolate_pad
#print axioms interpolate_zero
#print axioms interpolate_zero_iff
#print axioms OrientedBrauer.Matching.pattern_injective
#print axioms OrientedBrauer.point_circle
#print axioms OrientedBrauer.evaluatePoints
#print axioms OrientedBrauer.respects_pair
#print axioms OrientedBrauer.juxtapose_pair
#print axioms OrientedBrauer.map_cup
#print axioms OrientedBrauer.Insert.eval_push
#print axioms OrientedBrauer.Matching.eval_value
#print axioms OrientedBrauer.Matching.value_linearIndependent
