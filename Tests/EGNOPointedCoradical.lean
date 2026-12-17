/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:27:24 +08:00
-/
import CatLib.HopfAlgebra.PointedCoradical

/-! The first two stages of a pointed coalgebra, without a dimension bound. -/

open CatLib

universe u v
variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
  (h : IsPointedCoalgebra k C)

include h in
example : coalgebraCoradicalFiltration k C 0 =
    Submodule.span k (Set.range fun g : GroupLike k C => g.val) :=
  h.coradical_zero_eq_span

include h in
example : coalgebraCoradicalFiltration k C 1 ≤
    Submodule.span k {x : C | ∃ g : GroupLike k C, ∀ a : WithConv (C →ₗ[k] k),
      finiteRational.contract C a.ofConv (Coalgebra.comul (R := k) x) - a.ofConv g.val • x ∈
        coalgebraCoradicalFiltration k C 0} :=
  h.coradical_one_le_span

#print axioms CatLib.IsPointedCoalgebra.finrank_simple
#print axioms CatLib.IsPointedCoalgebra.finrank_simple_regular
#print axioms CatLib.IsPointedCoalgebra.exists_groupLike_of_simple
#print axioms CatLib.IsPointedCoalgebra.mem_jacobson_of_vanishes_on_groupLike
#print axioms CatLib.IsPointedCoalgebra.coradical_zero_eq_span
#print axioms CatLib.IsPointedCoalgebra.eq_zero_of_groupLikeDelta
#print axioms CatLib.IsPointedCoalgebra.groupLikeDelta_weight
#print axioms CatLib.IsPointedCoalgebra.coradical_one_le_span
