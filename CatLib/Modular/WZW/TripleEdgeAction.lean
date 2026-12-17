/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:39:47 +08:00
-/
module

public import CatLib.Modular.WZW.DoubleEdgeAction
public import CatLib.HopfAlgebra.Quantum.WeylTripleEdge
public import CatLib.HopfAlgebra.Quantum.TripleEdgeGeneric

/-! # Longest Weyl action for every finite Dynkin type

The remaining length-six braid is handled by the two orientations
of the triple bond. In particular this gives independence of the
quantum Weyl operator on a reduced expression, and the required
generator opposition for the longest word at every level.
-/

@[expose] public section
noncomputable section
namespace CatLib
open QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
set_option backward.isDefEq.respectTransparency false

namespace QuantumGroup.Lusztig.WeightModule.Weyl
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} (hX : X.HasIntegralWeights) {i j : ι}

theorem Transfers.triple (hij : i ≠ j) (hm : D.A i j * D.A j i = 3) :
    Transfers hX [j,i,j,i,j] i i :=
  Transfers.triple_of_identity hX hij (fun s n => tripleEdgeTransfer D s hij hm n)

theorem Transfers.of_finite (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 3) :
    Transfers hX (D.shortWord i j) i (D.edgeOpposite i j) := by
  by_cases h : D.A i j * D.A j i = 3
  · simpa [Datum.shortWord, Datum.edgeOpposite, h] using Transfers.triple hX hij h
  exact Transfers.of_bound_two hX hij (by omega)

end QuantumGroup.Lusztig.WeightModule.Weyl

namespace WZW.DynkinType
variable (t : DynkinType) (k : ℕ) {X : WeightModule (t.quantumDatum k)}

theorem edgeTransfers (hX : X.HasIntegralWeights) : EdgeTransfers hX :=
  fun _ _ hij => Transfers.of_finite hX hij (t.edge_bound k hij)

/-- Every pair of reduced expressions defines the same quantum Weyl operator. -/
theorem word_eq (hX : X.HasIntegralWeights) {l m : List (Fin t.rank)}
    (hl : t.IsReducedWord l) (hm : t.IsReducedWord m) (he : t.wordEval m = t.wordEval l) :
    word X hX l = word X hX m :=
  word_eq_of_reduced (t.edgeTransfers k hX) hl hm he

/-- The input to the longest-word crossing for all simple types, including G₂. -/
theorem longestAction : t.LongestAction k :=
  t.longestAction_of_edges k (fun _ => t.edgeTransfers k)

end WZW.DynkinType
end CatLib
