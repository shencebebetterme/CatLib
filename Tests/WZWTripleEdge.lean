/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:42:55 +08:00
-/
import CatLib.Modular.WZW.TripleEdgeAction

open CatLib.WZW CatLib.WZW.DynkinType CatLib.QuantumGroup.Lusztig
open WeightModule.Weyl

example (k : ℕ) : G₂.LongestAction k := G₂.longestAction k

example (k : ℕ) (X : G₂.WeightModules k) (hX : X.HasIntegralWeights) :
    word X hX [0,1,0,1,0,1] = word X hX [1,0,1,0,1,0] := by
  have he := (G₂.edgeTransfers k hX 1 0 (by decide)).braid (by decide)
    (G₂.edge_bound k (i := 1) (j := 0) (by decide))
  exact he

#print axioms Transfers.triple
#print axioms DynkinType.longestAction
#print axioms DynkinType.word_eq
