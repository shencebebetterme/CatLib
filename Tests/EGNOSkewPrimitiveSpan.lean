/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:24:27 +08:00
-/
import CatLib.HopfAlgebra.SkewPrimitiveSpan

open CatLib Coalgebra

universe u v
variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

example (x : C) (h : GroupLike k C)
    (hx : ∀ a : WithConv (C →ₗ[k] k), finiteRational.contract C a.ofConv
      (Coalgebra.comul (R := k) x) - a.ofConv h.val • x ∈
        Submodule.span k (Set.range (fun g : GroupLike k C => g.val))) :
    x ∈ Submodule.span k (Set.range (fun g : GroupLike k C => g.val) ∪
      {y : C | ∃ g h : GroupLike k C, IsSkewPrimitiveElem k g.val h.val y}) :=
  mem_span_skewPrimitive_of_weight x h hx

#print axioms mem_span_skewPrimitive_of_weight
