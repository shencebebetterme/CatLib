/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:02:34 +08:00
-/
module

public import CatLib.Modular.GaussianFourier
public import CatLib.Modular.WZW.Gaussian

/-! # Projective modular relation for the WZW matrices

The positive-exponent convention gives `(S T⁻¹)³ = γ • C`. Here `T` is the
diagonal of the conformal twists, `C` is charge conjugation, and `γ` is a
normalized finite Gauss sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier Weight
open scoped Classical

variable (t : DynkinType) (k : ℕ)

/-- The phase from completing the square and shifting by the Weyl vector. -/
def anomaly : ℂ :=
  weylScale (t.LevelGroup k) t.positiveCount *
    t.gaussian k (Submodule.Quotient.mk (vacuum t k).shifted) ^ 3 *
    ∑ x, (t.gaussian k x)⁻¹

/-- The modular relation in matrix entries. -/
theorem sts (a b : Weight t k) :
    ∑ j, t.normalizedS k a j * j.twist⁻¹ * t.normalizedS k j b =
      t.anomaly k * (a.twist * t.normalizedS k a b * b.twist) := by
  let P := t.rootPairing ℝ
  let β := t.base ℝ
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let : Fintype (Singular P β F.lattice κ q) := Fintype.ofFinite _
  have nz : (κ : ℝ) ≠ 0 := by exact_mod_cast (t.shiftedLevel_pos k).ne'
  let e := (Equiv.sumCongr (Equiv.prodCongr (t.shiftedEquiv k) (Equiv.refl t.WeylGroup))
      (Equiv.refl _)).trans
    (chart P β F.lattice κ q (F.period β κ) F.stable (fun _ _ => rfl) nz)
  have hs := stabilizer P β F.lattice κ q (F.period β κ) F.stable (fun _ _ => rfl)
    (F.translations κ) (Submodule.Quotient.mk_surjective _) nz
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  let r (i : Weight t k) := q i.shifted
  let K (i j : Weight t k) := kernel B (sign P) (r i) (r j)
  let s := weylScale (t.LevelGroup k) t.positiveCount
  let u := t.gaussian k (r (vacuum t k))
  have h (i : Weight t k) : t.gaussian k (r i) = i.twist * u := t.gaussian_shifted k i
  have he : ∑ j, K a j * (t.gaussian k (r j))⁻¹ * K j b =
      (∑ y, (t.gaussian k y)⁻¹) * (t.gaussian k (r a) * t.gaussian k (r b) * K a b) :=
    gaussian_orbits B (sign P) (levelBicharacter_symmetric F.form F.symmetric F.lattice κ)
      (t.gaussian k) (t.gaussian_ne_zero k) (t.gaussian_neg k) (t.gaussian_add k)
      (t.gaussian_weyl k) r e (fun _ _ => rfl) hs
      (levelBicharacter_invariant F.form F.symmetric F.lattice κ (fun _ _ => rfl)
        (fun w x y => F.invariant w x y)) (r a) (r b)
  have hu : u ≠ 0 := t.gaussian_ne_zero k _
  have hS (i j) : t.normalizedS k i j = s * K i j := rfl
  calc
    _ = s ^ 2 * u * ∑ j, K a j * (t.gaussian k (r j))⁻¹ * K j b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hS, hS, h, mul_inv_rev]
      field_simp
    _ = _ := by
      rw [he, h, h, hS]
      change _ = s * u ^ 3 * _ * _
      ring

/-- Diagonal twist in the weight basis. -/
def twistMatrix : Matrix (Weight t k) (Weight t k) ℂ := Matrix.diagonal Weight.twist

/-- The inverse twist in the positive Fourier convention. -/
def inverseTwist : Matrix (Weight t k) (Weight t k) ℂ :=
  Matrix.diagonal (fun i => i.twist⁻¹)

theorem sts_matrix :
    t.normalizedS k * t.inverseTwist k * t.normalizedS k =
      t.anomaly k • (t.twistMatrix k * t.normalizedS k * t.twistMatrix k) := by
  ext i j
  rw [inverseTwist, twistMatrix, Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  simp_rw [Matrix.mul_diagonal]
  exact t.sts k i j

theorem inverseTwist_mul : t.inverseTwist k * t.twistMatrix k = 1 := by
  rw [inverseTwist, twistMatrix, Matrix.diagonal_mul_diagonal]
  simp [twist_ne_zero]

theorem twistMatrix_mul : t.twistMatrix k * t.inverseTwist k = 1 := by
  rw [twistMatrix, inverseTwist, Matrix.diagonal_mul_diagonal]
  simp [twist_ne_zero]

theorem twistMatrix_star : star (t.twistMatrix k) = t.inverseTwist k := by
  ext a b
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, twistMatrix, inverseTwist]
  by_cases h : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Complex.star_def]
    apply mul_left_cancel₀ a.twist_ne_zero
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_twist, mul_inv_cancel₀ a.twist_ne_zero]
    simp
  · simp [h, Ne.symm h]

theorem twistMatrix_unitary : t.twistMatrix k ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, twistMatrix_star, twistMatrix_mul]

theorem inverseTwist_unitary : t.inverseTwist k ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ← twistMatrix_star, star_star, twistMatrix_star, inverseTwist_mul]

/-- The normalized Gauss sum is a phase. -/
theorem anomaly_norm : ‖t.anomaly k‖ = 1 := by
  let U := Matrix.unitaryGroup (Weight t k) ℂ
  have hs := t.normalizedS_unitary k
  have ht := t.twistMatrix_unitary k
  have h := Matrix.mem_unitaryGroup_iff.mp (U.mul_mem (U.mul_mem hs (t.inverseTwist_unitary k)) hs)
  have e := Matrix.mem_unitaryGroup_iff.mp (U.mul_mem (U.mul_mem ht hs) ht)
  rw [sts_matrix, star_smul, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul,
    Complex.star_def, Complex.mul_conj] at h
  have h0 := congrFun (congrFun h (vacuum t k)) (vacuum t k)
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  have ha : ‖t.anomaly k‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast h0
  nlinarith [norm_nonneg (t.anomaly k)]

theorem anomaly_ne_zero : t.anomaly k ≠ 0 := norm_ne_zero_iff.mp (by rw [anomaly_norm]; norm_num)

theorem twist_charge_comm :
    t.twistMatrix k * (t.charge k).permMatrix ℂ =
      (t.charge k).permMatrix ℂ * t.twistMatrix k := by
  ext a b
  rw [twistMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change a.twist * (if b ∈ (t.charge k).toPEquiv a then (1 : ℂ) else 0) =
    (if b ∈ (t.charge k).toPEquiv a then (1 : ℂ) else 0) * b.twist
  by_cases h : (t.charge k) a = b
  · subst b; simp
  · simp [h]

/-- The projective modular relation in the positive Fourier convention. -/
theorem modularRelation :
    (t.normalizedS k * t.inverseTwist k) ^ 3 =
      t.anomaly k • (t.charge k).permMatrix ℂ := by
  rw [pow_succ, sq, ← mul_assoc (t.normalizedS k * t.inverseTwist k), sts_matrix, Matrix.smul_mul, Matrix.smul_mul,
    mul_assoc (_ * _) (t.twistMatrix k), twistMatrix_mul, mul_one,
    ← mul_assoc, mul_assoc (t.twistMatrix k), ← sq, normalizedS_square,
    twist_charge_comm, mul_assoc, twistMatrix_mul, mul_one]

end CatLib.WZW.DynkinType
