/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:12:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.EdgeWord
public import CatLib.HopfAlgebra.Quantum.WeylTransfer

/-! # From rank-two transport to a quantum braid relation -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
variable {k ι : Type} [Field k] (D : Datum k ι) {i j : ι}

namespace Datum

/-- The possible orientations and edge multiplicities in finite rank two. -/
theorem edge_cases (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 3) :
    D.A i j = 0 ∧ D.A j i = 0 ∨
    D.A i j = -1 ∧ D.A j i = -1 ∨
    D.A i j = -1 ∧ D.A j i = -2 ∨ D.A i j = -2 ∧ D.A j i = -1 ∨
    D.A i j = -1 ∧ D.A j i = -3 ∨ D.A i j = -3 ∧ D.A j i = -1 := by
  have hi := D.offDiag_nonpos i j hij
  have hj := D.offDiag_nonpos j i (Ne.symm hij)
  have hd := D.symm i j
  have hp : 0 < (D.d i : ℤ) := by exact_mod_cast D.pos i
  have hp' : 0 < (D.d j : ℤ) := by exact_mod_cast D.pos j
  by_cases he : D.A i j = 0
  · exact Or.inl ⟨he, (mul_eq_zero.mp (by rw [← hd, he, mul_zero])).resolve_left hp'.ne'⟩
  have he' : D.A j i ≠ 0 := fun h =>
    he ((mul_eq_zero.mp (by rw [hd,h,mul_zero])).resolve_left hp.ne')
  have ha : D.A i j = -1 ∨ D.A j i = -1 := by
    by_contra! hs
    nlinarith [show D.A i j ≤ -2 by omega, show D.A j i ≤ -2 by omega]
  rcases ha with h | h <;> rw [h] at hm <;> omega

theorem param_single (hi : D.A i j = -1) (hj : D.A j i = -1) :
    D.param i = D.param j := by
  have h := D.symm i j
  rw [hi, hj, mul_neg_one, mul_neg_one] at h
  rw [param, param, show D.d i = D.d j by omega]

end Datum
namespace Lusztig.WeightModule.Weyl
variable {D} {X : WeightModule D} {hX : X.HasIntegralWeights}

theorem edge_coordinate (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 3) (a : ι → ℤ) :
    degree D (D.shortWord i j) a (D.edgeOpposite i j) = a i := by
  rcases D.edge_cases hij hm with h|h|h|h|h|h <;>
    norm_num [Datum.shortWord, Datum.edgeOpposite, degree, reflectedDegree, D.diag, h.1, h.2] <;>
    ring

theorem Transfers.braid (h : Transfers hX (D.shortWord i j) i (D.edgeOpposite i j))
    (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 3) :
    word X hX (D.braidWord i j) = word X hX (D.braidWord j i) := by
  rw [D.braidWord_swap i j, Datum.braidWord]
  refine h.move (edge_coordinate hij hm) ?_
  rw [Datum.edgeOpposite]
  split
  · rcases D.edge_cases hij hm with h|h|h|h|h|h <;>
      first | exact D.param_single h.1 h.2 | norm_num [h.1, h.2] at *
  · rfl

end Lusztig.WeightModule.Weyl
end CatLib.QuantumGroup
