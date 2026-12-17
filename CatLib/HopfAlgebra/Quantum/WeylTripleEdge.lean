/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:35:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleSpecialization
public import CatLib.HopfAlgebra.Quantum.WeylDoubleEdge

/-! # Quantum Weyl transfer at a triple bond

The middle identity compares three forward reflections to two inverse
reflections. All operations take place on integral weight modules, with
the original sign and torus normalization of the Weyl operators.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Finset Triple
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} (hX : X.HasIntegralWeights) {i j : ι}

theorem conj_inverseSelf (i : ι) (s : Half) (n : ℕ) :
    (equiv X i hX).conj (X.obj.ρ (inverseSelfDP D i s n)) = X.obj.ρ (dp D s i n) := by
  apply conj_eq
  intro a x hx
  cases s
  · rw [inverseSelfDP, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ (X.hasWeight_of_proj (hx.shift .neg i n).proj i),
      map_smul, map_smul, conjugate_neg i hx, smul_smul, smul_smul,
      ← mul_pow, ← mul_pow, mul_assoc, mul_neg, neg_mul_neg, ← weight_add, ← weight_add, Pi.add_apply,
      displacement, D.diag, show 1+(n : ℤ)+(a i+n*(-2)+(-1-a i+n)) = 0 by ring,
      weight_zero, one_pow, one_smul]
  · rw [inverseSelfDP, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ ((X.hasWeight_of_proj (hx.shift .pos i n).proj).torusInv_apply i),
      map_smul, map_smul, conjugate_pos i hx, smul_smul, smul_smul,
      ← mul_pow, ← mul_pow, mul_assoc, mul_neg, neg_mul_neg, ← weight_add, ← weight_add, Pi.add_apply,
      displacement, D.diag, show -1+(n : ℤ)+(-(a i+n*2)+(1+a i+n)) = 0 by ring,
      weight_zero, one_pow, one_smul]

theorem conj_inverseOff (hij : i ≠ j) (s : Half) (n : ℕ) :
    (equiv X i hX).conj (X.obj.ρ (inverseOffDP D i s j n)) = X.obj.ρ (dp D s j n) := by
  have e := conj_reverse i hij n hX s
  cases s
  · simp only [inverseOffDP, map_smul, e]
    exact smul_inv_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) _
  · simpa only [inverseOffDP, one_pow, one_smul] using e

theorem conj_twiceOff (hij : i ≠ j) (s : Half) (n : ℕ) :
    (equiv X j hX).conj ((equiv X i hX).conj (X.obj.ρ (dp D s j n))) =
      X.obj.ρ (twiceOffDP D i s j n) := by
  rw [conj_dp]
  cases s
  · rw [reflectedDP_pos D hij]
    simp only [twiceOffDP, higherAdjoint, sub_self, zero_add, map_sum, map_smul, map_mul,
      conj_mul, conj_dp]
  · rw [reflectedDP_neg D hij]
    simp only [twiceOffDP, higherAdjoint, sub_self, zero_add, map_sum, map_smul, map_mul,
      conj_mul, conj_dp, one_pow, one_smul]

private theorem conj_pow (j : ι) (f : Module.End k X.obj.V) (n : ℕ) :
    (equiv X j hX).conj (f^n) = ((equiv X j hX).conj f)^n := by
  induction n with
  | zero => ext; simp
  | succ n ih => rw [pow_succ, conj_mul, ih, pow_succ]

theorem conj_twiceSelf (i j : ι) (s : Half) (n : ℕ) :
    (equiv X j hX).conj ((equiv X i hX).conj (X.obj.ρ (dp D s i n))) =
      X.obj.ρ (twiceSelfDP D i s j n) := by
  cases s
  · rw [conj_pos]
    simp only [twiceSelfDP, map_mul, map_smul, map_pow, conj_mul, conj_pow,
      conj_dp, conj_torusInv_all]
  · rw [conj_neg]
    simp only [twiceSelfDP, map_mul, map_smul, map_pow, conj_mul, conj_pow,
      conj_dp, conj_torus_all]

theorem conj_tripleEdge (hij : i ≠ j) {s : Half} {n : ℕ} (h : tripleEdgeIdentity D s i j n) :
    let z := n * D.mult j i
    (equiv X i hX).conj ((equiv X j hX).conj ((equiv X i hX).conj
      (X.obj.ρ (higherAdjoint D s j z (dp D s i n) z)))) =
      X.obj.ρ (reverseAdjoint D s j z (dp D s i n) z) := by
  dsimp only
  have e := congrArg (fun v => (equiv X i hX).conj (X.obj.ρ v))
    (specialize_identity D s hij h)
  simp only [map_sum, map_smul, map_mul, conj_mul, conj_inverseSelf, conj_inverseOff hX hij] at e
  simp only [higherAdjoint, reverseAdjoint, sub_self, zero_add, map_sum, map_smul, map_mul,
    conj_mul, conj_twiceSelf, conj_twiceOff hX hij]
  exact e

theorem Transfers.triple_of_identity (hij : i ≠ j)
    (h : ∀ s n, tripleEdgeIdentity D s i j n) : Transfers hX [j,i,j,i,j] i i := by
  intro s n
  have e := conj_reverse j (Ne.symm hij) n hX s
  rw [word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply,
    word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply,
    word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply,
    word_cons, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply,
    word_conj_dp, rootVector_singleton]
  cases s
  · rw [reflectedDP_pos D (Ne.symm hij), map_smul, map_smul, map_smul, map_smul,
      conj_tripleEdge hX hij (h .pos n), map_smul, e]
    exact smul_inv_smul₀ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) _
  · rw [reflectedDP_neg D (Ne.symm hij), conj_tripleEdge hX hij (h .neg n), e]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
