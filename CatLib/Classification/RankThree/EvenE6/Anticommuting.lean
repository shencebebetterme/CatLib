/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:04:25 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Coordinates

/-! # Simultaneously normalizing two anticommuting involutions

A nonzero row of `1 + A` has eigenvalue one for right multiplication by
`A`. Applying `F` to it produces a second basis vector with eigenvalue
minus one. This gives a normalized basis without a positivity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open Matrix

def signMatrix : Two := !![1,0; 0,-1]
def swapMatrix : Two := !![0,1; 1,0]

/-- Opposite eigenvalues and a nonvanishing first row force the two
rows of the intertwiner to be independent. -/
private theorem full_rank {A F U : Two}
    (ha : U * A = signMatrix * U) (hf : U * F = swapMatrix * U)
    {k : Slot} (hk : U 0 k ≠ 0) : U.det ≠ 0 := by
  intro eq
  rw [det_fin_two,sub_eq_zero] at eq
  have dep (i j : Slot) : U 0 i * U 1 j = U 1 i * U 0 j := by
    fin_cases i <;> fin_cases j <;> simp [mul_comm,eq] <;> ring
  have d (j : Slot) : U 0 k * (U*A) 1 j = U 1 k * (U*A) 0 j := by
    simp only [Matrix.mul_apply,Finset.mul_sum,← mul_assoc,dep]
  have r (j : Slot) : U 1 j = 0 := by
    have e := d j
    rw [ha] at e
    simp [signMatrix,Matrix.mul_apply,Fin.sum_univ_two] at e
    apply (mul_eq_zero.mp (show U 0 k * U 1 j = 0 from by
      linear_combination (dep k j - e) / 2)).resolve_left hk
  have e := congrFun (congrFun hf 1) k
  simp [swapMatrix,Matrix.mul_apply,Fin.sum_univ_two,r] at e
  exact hk e.symm

theorem normalize_involutions {A F : Two} (a : A * A = 1) (f : F * F = 1)
    (c : A * F = -(F * A)) :
    ∃ u : Twoˣ, u.val * A = signMatrix * u.val ∧ u.val * F = swapMatrix * u.val := by
  have nz : 1 + A ≠ 0 := by
    intro h
    have t : A = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    rw [t,neg_mul,mul_neg,neg_neg,one_mul,mul_one] at c
    have z : F = 0 := by
      ext i j
      have w := congrFun (congrFun c i) j
      rw [Matrix.neg_apply] at w
      rw [Matrix.zero_apply]
      linear_combination -w / 2
    exact zero_ne_one (by rwa [z,zero_mul] at f)
  obtain ⟨i,k,h⟩ : ∃ i k, (1 + A) i k ≠ 0 := by
    by_contra! e
    exact nz (Matrix.ext e)
  let P := 1 + A
  let U : Two := of fun r j => if r = 0 then P i j else (P * F) i j
  have p : P * A = P := by simp [P,add_mul,a,add_comm]
  have q : P * F * A = -(P * F) := by
    rw [Matrix.mul_assoc,← neg_eq_iff_eq_neg.mpr c,mul_neg,← Matrix.mul_assoc,p]
  have r : P * F * F = P := by rw [Matrix.mul_assoc,f,mul_one]
  have u : U * A = signMatrix * U := by
    ext l j
    fin_cases l
    · simpa [U,signMatrix,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun p i) j
    · simpa [U,signMatrix,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun q i) j
  have v : U * F = swapMatrix * U := by
    ext l j
    fin_cases l
    · simp [U,swapMatrix,Matrix.mul_apply,Fin.sum_univ_two]
    · simpa [U,swapMatrix,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun r i) j
  exact ⟨GeneralLinearGroup.mkOfDetNeZero U (full_rank u v (k := k) h),u,v⟩

end CatLib.EvenE6
