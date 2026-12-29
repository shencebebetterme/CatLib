/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:04:38 +08:00
-/
import CatLib.Models.VerlindeTwo.DividedPaths

open CatLib.QuantumSL2
open CatLib VerlindeTwo

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d e u v : Weight) (r : RootOperator) (n : ℕ)

example : dividedPower hq e r n * pathMatrix q a b c d e u v =
    pathMatrix q a b c d e u v * dividedPower hq d r n :=
  (path_divided hq a b c d e u v).powers r n

include hq in
example (i : BasisIndex e) (j : BasisIndex d) (h : pathMatrix q a b c d e u v i j ≠ 0) :
    basisWeight e i = basisWeight d j :=
  (path_divided hq a b c d e u v).weights i j h

#print axioms DividedIntertwines.id
#print axioms DividedIntertwines.comp
#print axioms DividedIntertwines.product
#print axioms DividedOperators.tensor_t_assoc
#print axioms DividedIntertwines.associate
#print axioms tensor_dividedAction
#print axioms inc_divided
#print axioms proj_divided
#print axioms path_divided
