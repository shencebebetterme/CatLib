/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:01:33 +08:00
-/
module

public import CatLib.Modular.ProjectiveActionOver
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Torsion of the normalized Gauss sum (EGNO 8.18.2–3)

The two modular relations give a bound of four times the rank times any
common period of the twists. This step is independent of bounds on the
twist exponent itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
  (hm : r.IsModular k)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "T" => diagonal (fun i : L => (twistScalar k r i)⁻¹)
local notation "D" => ∑ i : L, ribbonSimpleDimensionOver k r i ^ 2
local notation "g₋" => negativeGaussSum k r
local notation "g₊" => positiveGaussSum k r

include hm

/-- EGNO 8.16.2. For either normalization of the Hopf-link matrix,
the scalar in the cubic relation is the inverse multiplicative central charge. -/
theorem normalized_modular_relations {z : k} (hz : z ^ 2 = D) :
    (z⁻¹ • S) ^ 4 = 1 ∧
      ((z⁻¹ • S) * T) ^ 3 = (g₊ / z)⁻¹ • (z⁻¹ • S) ^ 2 := by
  have nz : z ≠ 0 := fun ez => ribbonGlobalDimension_ne_zero_over k r hm
    (hz.symm.trans (by simp [ez]))
  have e : (g₊ / z)⁻¹ = g₋ / z := by
    apply inv_eq_of_mul_eq_one_right
    rw [div_mul_div_comm, positive_mul_negativeGaussSum k r hm, ← sq, hz]
    exact div_self (ribbonGlobalDimension_ne_zero_over k r hm)
  constructor
  · rw [smul_pow, sMatrix_pow_four_over k r hm, smul_smul, ← hz,
      ← pow_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 4 nz), one_smul]
  · rw [smul_mul_assoc, smul_pow, sMatrix_mul_inverseTwist_cube_over k r hm,
      smul_pow, smul_smul, smul_smul, e]
    congr 1
    ring

/-- For either choice of `z² = dim(C)` and a common period `N` of the twists,
the order of `τ⁺ / z` divides `4 · rank(C) · N`. -/
theorem normalizedGaussSum_pow_eq_one {z : k} (hz : z ^ 2 = D) {N : ℕ}
    (period : ∀ i : L, twistScalar k r i ^ N = 1) :
    (g₊ / z) ^ (4 * Fintype.card L * N) = 1 := by
  let n := Fintype.card L
  have nz : z ≠ 0 := fun ez => ribbonGlobalDimension_ne_zero_over k r hm
    (hz.symm.trans (by simp [ez]))
  have detS : (S).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sMatrix_over k r hm))
  have detT : (T).det ^ N = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_pow]
    simp [inv_pow, period]
  have four : ((S).det / z ^ n) ^ 4 = 1 := by
    have e := congrArg Matrix.det (sMatrix_pow_four_over k r hm)
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, ← hz] at e
    rw [div_pow, e, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show 2 * (2 * Fintype.card L) = n * 4 by dsimp [n]; omega]
    exact div_self (pow_ne_zero _ nz)
  have cube : (g₋ / z) ^ n = (S).det / z ^ n * (T).det ^ 3 := by
    have e := congrArg Matrix.det (sMatrix_mul_inverseTwist_cube_over k r hm)
    rw [Matrix.det_pow, Matrix.det_mul, Matrix.det_smul, Matrix.det_pow, mul_pow] at e
    have q : g₋ ^ n = (S).det * (T).det ^ 3 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 detS)
      rw [← e]
      ring
    rw [div_pow, q]
    ring
  have inv : g₊ / z * (g₋ / z) = 1 := by
    rw [div_mul_div_comm, positive_mul_negativeGaussSum k r hm, ← sq, hz]
    exact div_self (ribbonGlobalDimension_ne_zero_over k r hm)
  have neg : (g₋ / z) ^ (4 * Fintype.card L * N) = 1 := by
    rw [Nat.mul_comm 4, pow_mul, pow_mul, cube, mul_pow, four, one_mul,
      ← pow_mul, ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm (3 * 4), pow_mul, detT, one_pow]
  have e := congrArg (· ^ (4 * Fintype.card L * N)) inv
  rwa [mul_pow, neg, mul_one, one_pow] at e

/-- EGNO 8.18.3. The multiplicative central charge is a root of unity. -/
theorem normalizedGaussSum_isOfFinOrder {z : k} (hz : z ^ 2 = D) :
    IsOfFinOrder (g₊ / z) := by
  let : Nonempty L := ⟨fusionUnitClass (C := C) k⟩
  let N := Finset.univ.lcm fun i : L => orderOf (twistScalar k r i)
  have pos : N ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ =>
    (twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i)).orderOf_pos.ne'
  have period (i : L) : twistScalar k r i ^ N = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Finset.mem_univ i))
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.mul_pos (Nat.mul_pos (by decide) Fintype.card_pos) (Nat.pos_of_ne_zero pos),
      normalizedGaussSum_pow_eq_one k r hm hz period⟩

end CatLib.FusionCenter
