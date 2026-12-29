/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:32:33 +08:00
-/
module

public import CatLib.Modular.LevelReduction
public import CatLib.Modular.CongruenceGaloisWord

/-! # Coprime moments of a congruence representation

Evaluating the diagonal word between twist-fixed vectors turns a weighted
moment of the inverse twists into a diagonal translate of the inversion matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped Classical MatrixGroups

variable {N : ℕ} [NeZero N] {L : Type*} [Fintype L] {θ : L → ℂ} {S : L → L → ℂ}
  (M : CongruenceMatrices (N := N) θ S)
local notation "R" => ZMod N

/-- Any twist-fixed entry of `S U(-q) S` equals that of `S H(-q)`. -/
theorem CongruenceMatrices.twist_fixed_moment (v w : L) (hv : θ v = 1) (hw : θ w = 1)
    (q : ℕ) (u : Rˣ) (hu : (↑u⁻¹ : R) = -(q : R)) :
    ∑ i, S i w * (θ i)⁻¹ ^ q * S v i =
      M.action (inversion R) (M.action (diagonal u⁻¹) (basisVector v)) w := by
  let ρ := coordinateMatrix.comp M.action
  let n := (u : R).val
  let m := (↑u⁻¹ : R).val
  have neg (i : L) : θ i ^ m = (θ i)⁻¹ ^ q := by
    have dv : N ∣ m + q := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, hu, neg_add_cancel]
    obtain ⟨a,ha⟩ := dv
    have e : θ i ^ m * θ i ^ q = 1 := by
      rw [← pow_add, ha, pow_mul, M.upper_pow_level, one_pow]
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left e
  have entry (i j : L) : ρ (inversion R) i j = S j i :=
    (coordinateMatrix_apply _ _ _).trans (M.inversion_coord j i)
  have U : ρ (upper (u : R)) = Matrix.diagonal (fun i => θ i^n) := by
    simpa only [ρ, MonoidHom.comp_apply, n, ZMod.natCast_zmod_val] using M.upper_matrix n
  have V : ρ (upper (↑u⁻¹ : R)) = Matrix.diagonal (fun i => (θ i)⁻¹ ^ q) := by
    have h : ρ (upper (↑u⁻¹ : R)) = Matrix.diagonal (fun i => θ i^m) := by
      simpa only [ρ, MonoidHom.comp_apply, m, ZMod.natCast_zmod_val] using M.upper_matrix m
    simp_rw [h, neg]
  have word := (diagonal_word u).trans (diagonal_mul_inversion u)
  have h := congrArg (fun g => ρ g w v) word
  change _ = coordinateMatrix (M.action (inversion R * diagonal u⁻¹)) w v at h
  rw [coordinateMatrix_apply, map_mul M.action, LinearIsometryEquiv.coe_mul, Function.comp_apply] at h
  rw [← h]
  simp only [map_mul, U, V, Matrix.mul_diagonal, hv, one_pow, mul_one]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hw, one_pow, one_mul, entry]

/-- The vacuum entry of `S U(-q) S` equals that of `S H(-q)`. -/
theorem CongruenceMatrices.vacuum_moment (v : L) (hv : θ v = 1)
    (q : ℕ) (u : Rˣ) (hu : (↑u⁻¹ : R) = -(q : R)) :
    ∑ i, S i v * (θ i)⁻¹ ^ q * S v i =
      M.action (inversion R) (M.action (diagonal u⁻¹) (basisVector v)) v :=
  M.twist_fixed_moment v v hv hv q u hu

end CatLib.CongruenceProjection
