/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:25:51 +08:00
-/
import CatLib.HopfAlgebra.SkewPrimitiveIndependence

open CatLib CatLib.TaftWilson CatLib.GrouplikeExtension
open scoped Classical DirectSum

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

example : Function.Injective (directSumMap k C) := directSumMap_injective k C

example (g h : GroupLike k C) (x : Coalgebra.skewPrimitive k g.val h.val) :
    directSumMap k C (DirectSum.lof k (GroupLike k C × GroupLike k C)
      (fun p => Parameters p.1 p.2) (g, h) (Submodule.Quotient.mk x)) =
      (groupLikeSpan k C).mkQ x.val :=
  directSumMap_lof_mk g h x

-- The diagonal summand consists of actual primitives, with no trivial line.
example (g : GroupLike k C) (x : Coalgebra.skewPrimitive k g.val g.val)
    (hx : x.val ∈ groupLikeSpan k C) : x.val = 0 := by
  simpa using (mem_groupLikeSpan_iff g g x).mp hx

#check directSumMap
#check directSumMap_lof_mk
#print axioms mem_groupLikeSpan_iff
#print axioms parameterMap_injective
#print axioms directSumMap_injective
