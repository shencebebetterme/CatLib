/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:22:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylSpecialization
public import CatLib.HopfAlgebra.Quantum.WeylSingleEdge
public import CatLib.HopfAlgebra.Quantum.DoubleEdgeGeneric

/-! # Double-bond transfer after specialization

Transport the generic divided-power identity to integral weight modules.
The outer reflections then cancel by the reversed adjoint formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] {D : Datum k ι} {i j : ι}

/-- Specialization of the middle reflection in the length-three transfer. -/
theorem doubleEdgeIdentity.specialize (hij : i ≠ j) {s : Half} {n : ℕ}
    (h : doubleEdgeIdentity D s i j n) :
    let z := n * D.mult j i
    ∑ b ∈ range (z+1), (-weight (D.param j) 1)^b •
      (reflectedDP D i s j (z-b) * reflectedDP D i s i n * reflectedDP D i s j b) =
      reverseAdjoint D s j z (dp D s i n) z := by
  simp only [reverseAdjoint, sub_self, zero_add]
  unfold doubleEdgeIdentity at h
  refine Specializes.eq ?_ ?_ h
  · exact Specializes.sum fun b _ =>
      (((Specializes.off D hij s _).mul (Specializes.self D i s n)).mul
        (Specializes.off D hij s b)).signedWeight j 1 b
  · exact Specializes.sum fun b _ =>
      (((Specializes.power D s j b).mul (Specializes.power D s i n)).mul
        (Specializes.power D s j _)).signedWeight j 1 b

namespace WeightModule.Weyl
variable {X : WeightModule D} (hX : X.HasIntegralWeights)

theorem conj_doubleEdge (hij : i ≠ j) {s : Half} {n : ℕ} (h : doubleEdgeIdentity D s i j n) :
    let z := n * D.mult j i
    (equiv X i hX).conj (X.obj.ρ (higherAdjoint D s j z (dp D s i n) z)) =
      X.obj.ρ (reverseAdjoint D s j z (dp D s i n) z) := by
  dsimp only
  rw [← h.specialize hij]
  simp only [higherAdjoint, sub_self, zero_add, map_sum, map_smul, map_mul, conj_mul, conj_dp]

theorem Transfers.double_of_identity (hij : i ≠ j)
    (h : ∀ s n, doubleEdgeIdentity D s i j n) : Transfers hX [j,i,j] i i := by
  intro s n
  have e := conj_reverse j (Ne.symm hij) n hX s
  rw [word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, word_cons,
    ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, word_conj_dp, rootVector_singleton]
  cases s
  · rw [reflectedDP_pos D (Ne.symm hij), map_smul, map_smul,
      conj_doubleEdge hX hij (h .pos n), map_smul, e]
    exact smul_inv_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) _
  · rw [reflectedDP_neg D (Ne.symm hij), conj_doubleEdge hX hij (h .neg n), e]

theorem Transfers.double (hij : i ≠ j) (hm : D.A i j * D.A j i = 2) : Transfers hX [j,i,j] i i :=
  Transfers.double_of_identity hX hij (fun s n => doubleEdgeTransfer D s hij hm n)

theorem Transfers.of_bound_two (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 2) :
    Transfers hX (D.shortWord i j) i (D.edgeOpposite i j) := by
  by_cases h : D.A i j * D.A j i = 2
  · simpa [Datum.shortWord, Datum.edgeOpposite, h] using Transfers.double hX hij h
  exact Transfers.of_simply_laced hX hij (by omega)

end WeightModule.Weyl
end CatLib.QuantumGroup.Lusztig
