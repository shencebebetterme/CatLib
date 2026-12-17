/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:39:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiTwists
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # Integral matrix coefficients of a rank-one perturbation

Suppose A has period N and B = A + uφ has integral eigenvalues.
The coefficients φ(A^i u) occur in a monic polynomial of degree N.
Every root is either an N-th root of unity or an eigenvalue of B,
as witnessed by the finite geometric sum applied to u.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : End ℂ V) (u : V) (φ : Dual ℂ V) {N : ℕ}

private def series (N : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range N, C (φ ((A^(N-1-i)) u)) * X^i

private theorem coeff_series (j : ℕ) :
    (series A u φ N).coeff j = if j < N then φ ((A^(N-1-j)) u) else 0 := by
  simp [series,finsetSum_coeff]

private theorem monic (hN : 0 < N) : (X^N - 1 - series A u φ N).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one N
  · apply (natDegree_sub_le _ _).trans; apply max_le
    · apply (natDegree_sub_le _ _).trans; apply max_le <;> simp
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_le_of_degree_le (degree_C_mul_X_pow_le _ _)).trans (Finset.mem_range.mp hi).le
  rw [coeff_sub,coeff_sub,coeff_X_pow,coeff_one,coeff_series]
  simp [hN.ne']

private def vector (N : ℕ) (z : ℂ) : V :=
  ∑ i ∈ Finset.range N, z^i • (A^(N-1-i)) u

private theorem telescope (per : A^N = 1) (z : ℂ) :
    z • vector A u N z - A (vector A u N z) = (z^N-1) • u := by
  let f (i : ℕ) := z^i • (A^(N-i)) u
  have step (i : ℕ) (hi : i ∈ Finset.range N) :
      z • (z^i • (A^(N-1-i)) u) - A (z^i • (A^(N-1-i)) u) = f (i+1) - f i := by
    have lt := Finset.mem_range.mp hi
    unfold f
    rw [map_smul,smul_smul,← End.mul_apply,← pow_succ' A,pow_succ' z,
      show N-1-i+1 = N-i by omega,show N-(i+1) = N-1-i by omega]
  unfold vector
  rw [Finset.smul_sum,map_sum,← Finset.sum_sub_distrib,Finset.sum_congr rfl step,
    Finset.sum_range_sub]
  simp [f,per,sub_smul]

theorem integral (hN : 0 < N) (per : A^N = 1)
    (spec : ∀ z, End.HasEigenvalue (A + φ.smulRight u) z → IsIntegral ℤ z)
    (k : ℕ) : IsIntegral ℤ (φ ((A^k) u)) := by
  let p := X^N - 1 - series A u φ N
  have roots (z : ℂ) (hz : p.IsRoot z) : IsIntegral ℤ z := by
    by_cases h : z^N = 1
    · exact IsIntegral.of_pow hN (h.symm ▸ isIntegral_one (R := ℤ))
    let v := vector A u N z
    have eq : φ v = z^N-1 := by
      have he : (series A u φ N).eval z = φ v := by
        simp only [series,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
          v,vector,map_sum,map_smul,smul_eq_mul,mul_comm]
      change p.eval z = 0 at hz
      rw [show p = X^N - 1 - series A u φ N from rfl,eval_sub,eval_sub,eval_pow,eval_X,eval_one,he] at hz
      exact (sub_eq_zero.mp hz).symm
    apply spec
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,fun e => h ?_⟩
    · change A v + φ v • u = z • v
      rw [eq,← telescope A u per]
      exact add_sub_cancel _ _
    rw [e,map_zero] at eq
    exact sub_eq_zero.mp eq.symm
  have hp : p.Monic := monic A u φ hN
  let j := N-1-k%N
  have km := Nat.mod_lt k hN
  have hj : j < N := by unfold j; omega
  have a := isIntegral_coeff_of_factors p (hp.leadingCoeff.symm ▸ isIntegral_one (R := ℤ))
    (IsAlgClosed.splits p) roots j
  have eq : A^(k%N) = A^k := by
    conv => rhs; rw [← Nat.mod_add_div k N,pow_add,pow_mul,per,one_pow,mul_one]
  have c : IsIntegral ℤ ((X^N - 1 : ℂ[X]).coeff j) := by
    rw [coeff_sub,coeff_X_pow,coeff_one]
    split_ifs <;> exact IsIntegral.sub (by first | exact isIntegral_zero | exact isIntegral_one)
      (by first | exact isIntegral_zero | exact isIntegral_one)
  have d := c.sub a
  unfold p at d
  rwa [coeff_sub (X^N-1) (series A u φ N),sub_sub_cancel,coeff_series,ite_eq_left hj,
    show N-1-j = k%N by unfold j; omega,eq] at d

end CatLib.Frobenius.RankOneUpdate
