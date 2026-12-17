/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:39:47 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.Classification.RankFour.Associativity

/-! # The multiplicity-one part of the rank-four census -/

@[expose] public section
namespace CatLib.RankFour

private instance (a b c d e f g h i j : ℤ) : Decidable (SelfDualEquations a b c d e f g h i j) := by
  unfold SelfDualEquations
  infer_instance

private instance (a b c d e f : ℤ) : Decidable (DualPairEquations a b c d e f) := by
  unfold DualPairEquations
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- A self-dual associative rank-four table of multiplicity one is already
a Table 1 model. Only the six self-dual multiplicity-one rows can occur. -/
theorem selfDual_binary_tables (a b c d e f g h i j : Fin 2)
    (eqs : SelfDualEquations a b c d e f g h i j) :
    ∃ m : Model, m.table.Isomorphic (selfDualTable a.val b.val c.val d.val e.val f.val g.val h.val i.val j.val) := by
  revert a b c d e f g h i j
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- In the dual-pair presentation the sole extra multiplicity-one solution
is the near-group table on C₃ with coefficient one. -/
theorem dualPair_binary_tables (a b c d e f : Fin 2) (eqs : DualPairEquations a b c d e f) :
    (∃ m : Model, m.table.Isomorphic (dualPairTable a.val b.val c.val d.val e.val f.val)) ∨
      dualPairTable a.val b.val c.val d.val e.val f.val = dualPairTable 1 1 0 0 0 1 := by
  revert a b c d e f
  decide +kernel

end CatLib.RankFour
