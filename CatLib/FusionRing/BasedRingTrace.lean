/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis
public import Mathlib.Algebra.Ring.Subring.Basic

/-! # The central averaging operator of a multifusion ring (EGNO 3.1.8) -/

@[expose] public section
noncomputable section

namespace CatLib.BasedRingData

open scoped Classical
variable {ι A : Type*} [Ring A] [Fintype ι] (B : BasedRingData ι A)

/-- The element obtained by averaging `x` over every basis vector and its dual. -/
def centralAverage (x : A) : A := ∑ i, B.basis i * x * B.basis (B.dual i)

omit [Fintype ι] in
/-- The matrix identity behind the central averaging formula. Cyclic symmetry twice gives
the coefficient in `m*i` as a coefficient in `j* * m`. -/
theorem coeff_rotate (m i j : ι) : B.coeff m i j = B.coeff (B.dual j) m (B.dual i) := by
  simpa only [B.dual_involutive j] using
    (B.coeff_cyclic m i (B.dual j)).trans (B.coeff_cyclic i (B.dual j) m)

/-- Expansion of `a*b` along the whole distinguished basis. -/
theorem sum_coeff_smul (a b : ι) :
    ∑ j, B.coeff a b j • B.basis j = B.basis a * B.basis b :=
  B.basis.sum_repr _

/-- The averaged element commutes with a basis vector. Expanding one product on each
side and interchanging the two finite sums reduces the calculation to `coeff_rotate`. -/
theorem basis_mul_centralAverage (m : ι) (x : A) :
    B.basis m * B.centralAverage x = B.centralAverage x * B.basis m := by
  calc
    _ = ∑ i, (B.basis m * B.basis i) * x * B.basis (B.dual i) := by
      simp [centralAverage, Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, B.coeff m i j • (B.basis j * x * B.basis (B.dual i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← B.sum_coeff_smul m i]
      simp [Finset.sum_mul, mul_assoc]
    _ = ∑ j, ∑ i, B.coeff (B.dual j) m (B.dual i) • (B.basis j * x * B.basis (B.dual i)) := by
      simp_rw [← B.coeff_rotate m]
      exact Finset.sum_comm
    _ = ∑ j, B.basis j * x * (B.basis (B.dual j) * B.basis m) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← B.sum_coeff_smul (B.dual j) m, Finset.mul_sum]
      simp_rw [mul_smul_comm]
      exact Equiv.sum_comp B.dual (fun i => B.coeff (B.dual j) m i • (B.basis j * x * B.basis i))
    _ = _ := by simp [centralAverage, Finset.sum_mul, mul_assoc]

/-- Proposition 3.1.8. The average of any ring element lies in the center, including
when the tensor unit of the corresponding based ring has several constituents. -/
theorem centralAverage_mem_center (x : A) : B.centralAverage x ∈ Subring.center A := by
  rw [Subring.mem_center_iff]
  have h : LinearMap.mulRight ℤ (B.centralAverage x) = LinearMap.mulLeft ℤ (B.centralAverage x) :=
    B.basis.ext (fun i => B.basis_mul_centralAverage i x)
  exact fun a => DFunLike.congr_fun h a

end CatLib.BasedRingData
