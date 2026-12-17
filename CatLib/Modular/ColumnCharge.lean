/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:25:15 +08:00
-/
module

public import CatLib.Modular.ColumnField
public import CatLib.Modular.GaussSumTorsion

/-! # Column exponents and the multiplicative central charge

The linear symmetry implies the bound of Gannon–Schopieray, Corollary
2.2. Projective symmetry alone gives a bound for the charge directly,
without choosing a cube root.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "g" => ribbonGaussSum r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "t" => twistScalar ℂ r
local notation "N" => columnExponent r u
local notation "ξ" => multiplicativeCentralCharge r

omit [Fintype (SimpleClass C)] in
theorem ribbonDimension_vacuum : d u = 1 :=
  (congrArg _ (pivotalDimension_iso r.toBraidingTwist.toPivotal (fusionUnitClassRepIso ℂ))).trans
    (pivotalDimension_unit r.toBraidingTwist.toPivotal)

include hm

theorem centralCharge_torsion : IsOfFinOrder ξ := by
  have h : (‖g‖ : ℂ) ^ 2 = ∑ i : L, (d i)^2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r hm]
  exact normalizedGaussSum_isOfFinOrder ℂ r hm h

/-- Proposition 2.1, assuming squared Galois symmetry for the linear lift. -/
theorem normalized_twist_bound {ζ : ℂ} (root : ζ ^ 3 = ξ)
    (symm : HasSquaredGaloisSymmetry r (fun i => t i / ζ)) (i : L) :
    orderOf (t i / ζ) ∣ carmichaelBound (2 * columnExponent r i) := by
  have fin : IsOfFinOrder ζ := IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r hm)
    (by decide : (3 : ℕ) ≠ 0)
  apply column_order_bound r hm symm i
  have tors := twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (t i) * orderOf ζ,
    Nat.mul_pos tors.orderOf_pos fin.orderOf_pos, ?_⟩
  rw [div_pow, pow_mul, pow_orderOf_eq_one, Nat.mul_comm, pow_mul, pow_orderOf_eq_one,
    one_pow, one_pow, div_one]

/-- Corollary 2.2 for a linear lift satisfying squared Galois symmetry. -/
theorem centralCharge_bound_of_linear {ζ : ℂ} (root : ζ ^ 3 = ξ)
    (symm : HasSquaredGaloisSymmetry r (fun i => t i / ζ)) :
    orderOf ξ ∣ carmichaelBound (2 * N) / 3 := by
  have h := orderOf_dvd_iff_pow_eq_one.mp (normalized_twist_bound r hm root symm u)
  rw [twistScalar_vacuum_over, one_div, inv_pow, inv_eq_one] at h
  rw [orderOf_dvd_iff_pow_eq_one, ← root, ← pow_mul,
    Nat.mul_div_cancel' (three_dvd_carmichaelBound (columnExponent_pos r u))]
  exact h

private theorem vacuum_permutation (σ : ℂ ≃ₐ[ℚ] ℂ) (fix : ∀ i, σ (d i) = d i) :
    ∃ π : Equiv.Perm L, (∀ i, σ (σ (t i)) = t (π i)) ∧ ∀ i, d i ^ 2 = d (π i) ^ 2 := by
  obtain ⟨π, move, ratios⟩ := ribbon_galois_twist_ratios r hm σ.toRingEquiv
  have vac : π u = u := by
    apply column_fixed_label r hm
    intro j
    rw [← move]
    change σ _ = _
    rw [ribbonDimension_vacuum, div_one]
    exact (congrArg σ (sMatrix_vacuum_over ℂ r j)).trans
      ((fix j).trans (sMatrix_vacuum_over ℂ r j).symm)
  have twist (i) : σ (σ (t i)) = t (π i) := by
    have e := ratios i u
    rw [vac, twistScalar_vacuum_over, div_one, div_one] at e
    exact e
  have weight (i) : d i ^ 2 = d (π i) ^ 2 := by
    have w := galois_normalized_weight r hm σ.toRingEquiv π move i
    change σ _ = _ at w
    simp only [map_div₀, map_sum, map_pow, fix] at w
    exact (div_left_inj' (ribbonGlobalDimension_ne_zero_over ℂ r hm)).mp w
  exact ⟨π, twist, weight⟩

omit hm in
theorem columnExponent_fixes_dimension (σ : ℂ ≃ₐ[ℚ] ℂ) (i : L) :
    (σ ^ N) (d i) = d i := by
  have h := columnExponent_fixes r u σ i
  rw [ribbonDimension_vacuum, div_one, sMatrix_vacuum_over] at h
  exact h

/-- Projective symmetry suffices to fix the charge by the square of any
automorphism that fixes the vacuum column. -/
theorem centralCharge_fixed_square (σ : ℂ ≃ₐ[ℚ] ℂ) (fix : ∀ i, σ (d i) = d i) :
    σ (σ ξ) = ξ := by
  obtain ⟨π, twist, weight⟩ := vacuum_permutation r hm σ fix
  have gauss : σ (σ g) = g := by
    change σ (σ (∑ i : L, t i * d i ^ 2)) = ∑ i : L, t i * d i ^ 2
    simp only [map_sum, map_mul, map_pow, fix, twist]
    exact (Finset.sum_congr rfl fun i _ => congrArg (t (π i) * ·) (weight i)).trans
      (Equiv.sum_comp π (fun j => t j * d j ^ 2))
  have h : (‖g‖ : ℂ) ^ 2 = ∑ i : L, d i ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r hm]
  have sq : σ (‖g‖ : ℂ) ^ 2 = (‖g‖ : ℂ) ^ 2 := by
    rw [← map_pow, h]
    simp only [map_sum, map_pow, fix]
  have norm : σ (σ (‖g‖ : ℂ)) = (‖g‖ : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · rw [e, e]
    · rw [e, map_neg, e, neg_neg]
  rw [multiplicativeCentralCharge, map_div₀, map_div₀, gauss, norm]

theorem centralCharge_projective_bound : orderOf ξ ∣ carmichaelBound (2 * N) := by
  apply orderOf_dvd_carmichaelBound (centralCharge_torsion r hm)
    (Nat.mul_pos (by decide) (columnExponent_pos r u))
  intro σ
  rw [two_mul, pow_add, AlgEquiv.mul_apply]
  exact centralCharge_fixed_square r hm _ (columnExponent_fixes_dimension r σ)

/-- The determinant of the unnormalized twist matrix obeys the same bound. -/
theorem twistProduct_bound : orderOf (∏ i : L, t i) ∣ carmichaelBound (2 * N) := by
  have fin : IsOfFinOrder (∏ i : L, t i) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, ribbonTwistLevel_pos r, ?_⟩
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => (ribbonTwistLevel_dvd_iff r _).mp dvd_rfl i
  apply orderOf_dvd_carmichaelBound fin (Nat.mul_pos (by decide) (columnExponent_pos r u))
  intro σ
  obtain ⟨π, twist, _⟩ := vacuum_permutation r hm _ (columnExponent_fixes_dimension r σ)
  rw [two_mul, pow_add, AlgEquiv.mul_apply, map_prod, map_prod]
  simp_rw [twist]
  exact Equiv.prod_comp π _

theorem centralCharge_det : ξ ^ (4 * Fintype.card L) = (∏ i : L, t i) ^ 12 := by
  let δ : ℂ := ‖g‖
  let A := δ⁻¹ • (S)
  let T := Matrix.diagonal (fun i : L => (t i)⁻¹)
  have h : δ ^ 2 = ∑ i : L, d i ^ 2 := by
    unfold δ
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r hm]
  obtain ⟨four, cube⟩ := normalized_modular_relations ℂ r hm h
  have f : A.det ^ 4 = 1 := by rw [← Matrix.det_pow, show A ^ 4 = 1 from four, Matrix.det_one]
  have eq : (A * T) ^ 3 = (ξ)⁻¹ • A ^ 2 := cube
  have det := congrArg Matrix.det eq
  rw [Matrix.det_pow, Matrix.det_mul, Matrix.det_smul (A ^ 2), Matrix.det_pow, mul_pow] at det
  have p := congrArg (· ^ 4) det
  rw [mul_pow, mul_pow, pow_right_comm A.det, f, one_pow, one_mul, pow_right_comm A.det,
    f, one_pow, mul_one, ← pow_mul, ← pow_mul, Nat.mul_comm (Fintype.card L)] at p
  unfold T at p
  rw [Matrix.det_diagonal, Finset.prod_inv_distrib, inv_pow, inv_pow] at p
  exact (inv_injective p).symm

/-- Corollary 2.2 without a lift hypothesis when three does not divide the rank. -/
theorem centralCharge_bound_of_rank (rank : Nat.Coprime 3 (Fintype.card L)) :
    orderOf ξ ∣ carmichaelBound (2 * N) / 3 := by
  let m := carmichaelBound (2 * N) / 3
  have eq : 3 * m = carmichaelBound (2 * N) :=
    Nat.mul_div_cancel' (three_dvd_carmichaelBound (columnExponent_pos r u))
  have a : orderOf ξ ∣ 3 * m := eq.symm ▸ centralCharge_projective_bound r hm
  have b : orderOf ξ ∣ (4 * Fintype.card L) * m := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, centralCharge_det r hm, ← pow_mul,
      show 12 * m = 4 * (3 * m) by omega, eq, Nat.mul_comm, pow_mul,
      orderOf_dvd_iff_pow_eq_one.mp (twistProduct_bound r hm), one_pow]
  have cop := (by decide : Nat.Coprime 3 4).mul_right rank
  have h := Nat.dvd_gcd a b
  rwa [Nat.gcd_mul_right, cop.gcd_eq_one, one_mul] at h

end CatLib.FusionCenter
