/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:13:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylBraid
public import CatLib.HopfAlgebra.Quantum.WeylInverse
public import CatLib.HopfAlgebra.Quantum.SingleEdgeAdjoint

/-! # Quantum generator transport across a single edge

The reflection at `j` and inverse reflection at `i` give the same
root vector on the opposite simple generators. This transfers both
families of divided powers and proves the length-three braid.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} (hX : X.HasIntegralWeights) {i j : ι}

/-- Transport over a single edge, at arbitrary divided order. -/
theorem Transfers.single (hi : D.A i j = -1) (hj : D.A j i = -1) :
    Transfers hX [i,j] i j := by
  have hij : i ≠ j := by rintro rfl; rw [D.diag] at hi; omega
  have em : D.mult i j = 1 := by simp [Datum.mult,hi]
  have em' : D.mult j i = 1 := by simp [Datum.mult,hj]
  intro s n
  have e := conj_reverse i hij n hX s
  rw [em, mul_one] at e
  rw [word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, word_conj_dp,
    rootVector_singleton]
  cases s
  · rw [reflectedDP_pos D (Ne.symm hij), em', mul_one, singleEdgeAdjoint D .pos hi hj,
      map_smul, map_smul, e, ← D.param_single hi hj]
    exact smul_inv_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) _
  · rw [reflectedDP_neg D (Ne.symm hij), em', mul_one, singleEdgeAdjoint D .neg hi hj]
    exact e

theorem Transfers.of_simply_laced (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 1) :
    Transfers hX (D.shortWord i j) i (D.edgeOpposite i j) := by
  rcases D.edge_cases hij (by omega) with h|h|h|h|h|h
  · simpa [Datum.shortWord, Datum.edgeOpposite, h.1, h.2] using
      Transfers.disconnected hX hij h.2
  · simpa [Datum.shortWord, Datum.edgeOpposite, h.1, h.2] using Transfers.single hX h.1 h.2
  all_goals norm_num [h.1, h.2] at hm

theorem braid_single (hi : D.A i j = -1) (hj : D.A j i = -1) :
    word X hX [i,j,i] = word X hX [j,i,j] := by
  have h := Transfers.single hX hi hj
  exact h.move (by intro a; simp [reflectedDegree, hi, hj, D.diag]; ring)
    (D.param_single hi hj)

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
