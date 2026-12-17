/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:57:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootFactorCoproduct
import CatLib.HopfAlgebra.Quantum.HigherExpansion
import Mathlib.Algebra.BigOperators.Intervals

/-! # The inverse simple-root factor

The convolution of the two divided-power expansions is the alternating
Gaussian sum. This computes the inverse even in orders where a quantum
factorial vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open Finset TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k]

namespace RootSeries
section
variable (D : Datum k ι) (i : ι)
local notation "q" => D.param i

/-- Reversing the parameter in the triangular power of the simple-root
coefficient and alternating its sign. -/
def inverseCoefficient (n : ℕ) : k :=
  coefficient D i n * (-weight q (1-n))^n

@[simp] theorem inverseCoefficient_zero : inverseCoefficient D i 0 = 1 := by
  simp [inverseCoefficient]

/-- Closed form with the opposite triangular exponent. -/
theorem inverseCoefficient_eq (n : ℕ) : inverseCoefficient D i n =
    (-1 : k)^n * ((q : k)⁻¹)^(n*(n-1)/2) * ((q : k) - (q : k)⁻¹)^n *
      quantumFactorial q n := by
  have htri : (1-(n:ℤ))*n = -(↑(((n*(n-1)/2)*2):ℕ):ℤ) := by
    rw [← sum_range_id, sum_range_id_mul_two]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_succ]; ring
  have hp : weight q (1-n)^n = (((q:k)^(n*(n-1)/2))⁻¹)^2 := by
    rw [weight_eq, ← zpow_natCast, ← zpow_mul, htri, zpow_neg, zpow_natCast,
      pow_mul, inv_pow]
  have hu := pow_ne_zero (n*(n-1)/2) (D.param i).ne_zero
  rw [inverseCoefficient, coefficient, neg_pow (weight q _), hp, inv_pow (q : k) (n*(n-1)/2)]
  field_simp

theorem inverseCoefficient_succ (n : ℕ) :
    inverseCoefficient D i (n+1) =
      inverseCoefficient D i n * (-weight q 1) * (1 - weight q (-2*(n+1))) := by
  have hp : (q : k)^n * (-weight q (1-((n+1 : ℕ) : ℤ)))^(n+1) =
      (-weight q (1-n))^n * (-weight q (-(n : ℤ))) := by
    rw [Nat.cast_succ, show 1-((n : ℤ)+1) = -n by omega, pow_succ, ← mul_assoc,
      ← mul_pow, show (q : k) = weight q 1 by rw [weight_eq, zpow_one], mul_neg (weight q 1),
      ← weight_add, ← sub_eq_add_neg]
  have he : quantumInteger k q (n+1 : ℕ) * ((q : k)-(q : k)⁻¹) =
      weight q (n+1) - weight q (-(n+1)) := by
    rw [quantumInteger,
      div_mul_cancel₀ _ (show (q : k) - (q : k)⁻¹ ≠ 0 from sub_ne_zero.mpr (D.admissible i)),
      Nat.cast_succ, weight_eq, weight_eq]
  have hh : (-weight q (-(n : ℤ))) * (weight q (n+1) - weight q (-(n+1))) =
      -weight q 1 * (1 - weight q (-2*(n+1))) := by
    rw [neg_mul, neg_mul, mul_sub, mul_sub, mul_one, ← weight_add, ← weight_add, ← weight_add,
      show -(n : ℤ) + (n+1) = 1 by omega, show -(n : ℤ) + -(n+1) = 1 + -2*(n+1) by omega]
  rw [inverseCoefficient, RootFactor.coefficient_succ, inverseCoefficient]
  calc
    _ = coefficient D i n *
        ((q : k)^n * (-weight q (1-((n+1 : ℕ) : ℤ)))^(n+1)) *
        (quantumInteger k q (n+1 : ℕ) * ((q : k)-(q : k)⁻¹)) := by ring
    _ = _ := by rw [hp, he, mul_assoc, mul_assoc, hh]; ring

theorem inverseCoefficient_mul (r t : ℕ) :
    inverseCoefficient D i r * coefficient D i t * quantumChoose q (r+t) r ^ 2 =
      (quantumChoose q (r+t) r * (-weight q (1-((r+t : ℕ) : ℤ)))^r) *
        coefficient D i (r+t) := by
  have h : weight q (-(r : ℤ) * t) * (-weight q (1-r))^r =
      (-weight q (1-((r+t : ℕ) : ℤ)))^r := by
    have hw : weight q (-(r : ℤ) * t) = weight q (-(t : ℤ)) ^ r := by
      rw [weight_eq, weight_eq, show -(r : ℤ) * t = -(t : ℤ) * r by ring,
        zpow_mul, zpow_natCast]
    rw [hw, ← mul_pow, mul_neg, ← weight_add, Nat.cast_add,
      show -(t : ℤ) + (1-r) = 1-(r+t) by ring]
  rw [inverseCoefficient]
  calc
    _ = (coefficient D i r * coefficient D i t * quantumChoose q (r+t) r) *
        (-weight q (1-r))^r * quantumChoose q (r+t) r := by ring
    _ = _ := by rw [← RootFactor.coefficient_add, mul_assoc _ (weight q _), h]; ring

end

variable {D : Datum k ι} (X Y : WeightModule D) (i : ι)
local notation "q" => D.param i

private theorem diagonal (n : ℕ) :
    ∑ r ∈ range (n+1), (inverseCoefficient D i r • term X Y i r) *
      (coefficient D i (n-r) • term X Y i (n-r)) =
    (∑ r ∈ range (n+1), quantumChoose q n r * (-weight q (1-n))^r) •
      (coefficient D i n • term X Y i n) := by
  rw [sum_smul]
  refine sum_congr rfl fun r hr => ?_
  rw [smul_mul_assoc, mul_smul_comm, term_mul, smul_smul, smul_smul,
    inverseCoefficient_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hr)),
    smul_smul]

/-- The two finite series have identity convolution on any tensor product. -/
theorem inverse_mul_series :
    series X Y i (inverseCoefficient D i) * series X Y i (coefficient D i) = 1 := by
  let N := bound X Y i + 1
  let f (r t : ℕ) := (inverseCoefficient D i r • term X Y i r) *
    (coefficient D i t • term X Y i t)
  rw [series, series, sum_mul]
  simp only [mul_sum]
  calc
    _ = ∑ r ∈ range N, ∑ t ∈ range (N-r), f r t := by
      symm
      refine sum_congr rfl fun r _ => sum_subset (range_mono (Nat.sub_le N r)) ?_
      intro t _ ht
      rw [mem_range] at ht
      have h : bound X Y i < r+t := by dsimp [N] at ht; omega
      unfold f
      rw [smul_mul_assoc, mul_smul_comm, term_mul, term_eq_zero X Y i h, smul_zero, smul_zero,
        smul_zero]
    _ = ∑ n ∈ range N, ∑ r ∈ range (n+1), f r (n-r) := (sum_range_diag_flip _ _).symm
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
      · simp [f]
      · intro n _ hn
        unfold f
        rw [diagonal, choose_alternating_inv _ _ (Nat.pos_of_ne_zero hn), zero_smul]

end RootSeries

open RootSeries
variable {D : Datum k ι} (X Y : WeightModule D) (i : ι)

/-- The inverse of the simple-root factor as a divided-power series. -/
theorem simpleRootFactor_symm :
    (simpleRootFactor X Y i).symm.toLinearMap = series X Y i (inverseCoefficient D i) := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (simpleRootFactor X Y i).surjective z
  rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun (inverse_mul_series X Y i) y).symm

theorem simpleRootFactor_symm_tmul (x : X.obj.V) (y : Y.obj.V) :
    (simpleRootFactor X Y i).symm (x ⊗ₜ[k] y) =
      ∑ n ∈ range (bound X Y i + 1),
        inverseCoefficient D i n • (X.obj.ρ (dp D .pos i n) x ⊗ₜ[k] Y.obj.ρ (dp D .neg i n) y) := by
  rw [← LinearEquiv.coe_coe (simpleRootFactor X Y i).symm, simpleRootFactor_symm]
  exact series_tmul X Y i _ x y

end CatLib.QuantumGroup.Lusztig.WeightModule
