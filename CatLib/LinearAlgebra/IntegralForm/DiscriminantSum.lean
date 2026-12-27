/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.IsotropicReduction
public import CatLib.LinearAlgebra.IntegralForm.StableEquivalence
public import CatLib.LinearAlgebra.MatrixInertia
public import CatLib.NumberTheory.QuadraticCharacterSum
public import CatLib.NumberTheory.QuadraticTheta

/-! # Gauss sums of discriminant forms

The sum on the cokernel of twice the matrix is determined by the integral
determinant and the real signature. Diagonalization over the rationals
reduces the computation to the one-variable theta sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralForm

open Finset Matrix Complex
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_two_smul_ne_zero {A : Matrix n n ℤ} (h : A.det ≠ 0) : ((2 : ℤ) • A).det ≠ 0 := by
  rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) h

/-- `exp (πi y A⁻¹ y / 2)` on the cokernel of `2A`. -/
def discriminantWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) :
    integralCokernel ((2 : ℤ) • A) → ℂ :=
  Quotient.lift (fun y => expPiI (dualPairing A y y / 2)) fun y y' hyy' => by
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1
      ((Submodule.quotientRel_def _).1 hyy')
    obtain rfl : y = y' + A *ᵥ ((2 : ℤ) • z) := by
      rw [mulVec_smul, ← smul_mulVec, hz, add_sub_cancel]
    show expPiI _ = expPiI _
    rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right,
      dualPairing_comm hA (A *ᵥ _) y', dualPairing_mulVec_right h, dualPairing_mulVec_right h,
      ← mul_one (expPiI (dualPairing A y' y' / 2))]
    rw [← expPiI_two_mul (y' ⬝ᵥ z + z ⬝ᵥ A *ᵥ z), ← AddChar.map_add_eq_mul]
    congr 1
    rw [dotProduct_smul, dotProduct_smul, mulVec_smul, smul_dotProduct,
      dotProduct_comm (A *ᵥ z) z]
    simp only [smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    ring

theorem discriminantWeight_mk {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) (y : n → ℤ) :
    discriminantWeight hA h (Submodule.Quotient.mk y) = expPiI (dualPairing A y y / 2) := rfl

theorem discriminantWeight_add {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (x y : n → ℤ) :
    discriminantWeight hA h (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
      discriminantWeight hA h (Submodule.Quotient.mk x) *
        discriminantWeight hA h (Submodule.Quotient.mk y) * expPiI (dualPairing A x y) := by
  rw [← Submodule.Quotient.mk_add, discriminantWeight_mk, discriminantWeight_mk,
    discriminantWeight_mk, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right, dualPairing_comm hA y x]
  ring

theorem conj_discriminantWeight_mul {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (x : integralCokernel ((2 : ℤ) • A)) :
    conj (discriminantWeight hA h x) * discriminantWeight hA h x = 1 := by
  induction x using Submodule.Quotient.induction_on with | H y => exact conj_expPiI_mul_self _

theorem discriminantWeight_quadratic {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (x y z : integralCokernel ((2 : ℤ) • A)) :
    discriminantWeight hA h (x + y + z) * discriminantWeight hA h x * discriminantWeight hA h y *
        discriminantWeight hA h z =
      discriminantWeight hA h (x + y) * discriminantWeight hA h (x + z) *
        discriminantWeight hA h (y + z) := by
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  induction z using Submodule.Quotient.induction_on with | H z => ?_
  rw [← Submodule.Quotient.mk_add, discriminantWeight_add, Submodule.Quotient.mk_add,
    discriminantWeight_add, discriminantWeight_add, discriminantWeight_add,
    dualPairing_add_left, AddChar.map_add_eq_mul]
  ring

/-! ### The value of the sum -/

/-- The one variable sum with a multiplier of either sign. -/
theorem sum_expPiI_sq_div (d : ℤ) (hd : d ≠ 0) :
    ∑ k ∈ range (2 * d.natAbs), expPiI ((k : ℚ) ^ 2 / (2 * d)) =
      (Real.sqrt (2 * d.natAbs) : ℂ) * cexp (Real.pi * I / 4 * d.sign) := by
  obtain hd | hd := hd.lt_or_gt
  · have hab : (d : ℚ) = -(d.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hd), neg_neg]
    have hv := congrArg conj (sum_range_exp_sq_div d.natAbs (by omega))
    rw [map_mul, conj_ofReal, map_sum, ← Complex.exp_conj] at hv
    rw [Int.sign_eq_neg_one_of_neg hd]
    convert hv using 2 with k
    · rw [expPiI_apply, ← Complex.exp_conj, hab]
      congr 1
      generalize d.natAbs = m
      simp [div_neg, Complex.conj_ofNat]
      ring
    · congr 1
      simp [Complex.conj_ofNat]
      ring
  · have hab : (d : ℚ) = (d.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hd)]
    have hv := sum_range_exp_sq_div d.natAbs (by omega)
    rw [Int.sign_eq_one_of_pos hd]
    convert hv using 2 with k
    · rw [expPiI_apply, hab]
      congr 1
      push_cast
      ring
    · simp

/-- The value of the sum for a diagonal matrix. -/
theorem sum_discriminantWeight_diagonal {d : n → ℤ} (h : (diagonal d).det ≠ 0)
    [Fintype (integralCokernel ((2 : ℤ) • diagonal d))] :
    ∑ x, discriminantWeight (isSymm_diagonal d) h x =
      ∏ i, ((Real.sqrt (2 * (d i).natAbs) : ℂ) * cexp (Real.pi * I / 4 * (d i).sign)) := by
  have hd : ∀ i, d i ≠ 0 := fun i hi => h (by rw [det_diagonal]; exact prod_eq_zero (mem_univ i) hi)
  let r : (∀ i, Fin (2 * (d i).natAbs)) → integralCokernel ((2 : ℤ) • diagonal d) :=
    fun k => Submodule.Quotient.mk fun i => ((k i : ℕ) : ℤ)
  have hinj : Function.Injective r := by
    intro k k' hk
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.eq _).1 hk)
    funext i
    have hi : 2 * d i * z i = (k i : ℤ) - (k' i : ℤ) := by
      have h := congrFun hz i
      rw [smul_mulVec, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, Pi.sub_apply, ← mul_assoc] at h
      exact h
    refine Fin.ext ?_
    have hdvd : (((2 * (d i).natAbs : ℕ)) : ℤ) ∣ (k i : ℤ) - (k' i : ℤ) := by
      rw [← hi]; push_cast; exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 (abs_dvd_self _)) _
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by
      have h1 := (k i).isLt
      have h2 := (k' i).isLt
      rw [abs_lt]; omega)
    omega
  have hcard : Fintype.card (integralCokernel ((2 : ℤ) • diagonal d)) =
      Fintype.card (∀ i, Fin (2 * (d i).natAbs)) := by
    rw [← Nat.card_eq_fintype_card, natCard_integralCokernel (det_two_smul_ne_zero h), det_smul,
      det_diagonal, Fintype.card_pi, Int.natAbs_mul, Int.natAbs_pow,
      ← Int.natAbsHom_apply (∏ i, d i), map_prod]
    simp [prod_mul_distrib]
  have hbij : Function.Bijective r :=
    (Fintype.bijective_iff_injective_and_card r).2 ⟨hinj, hcard.symm⟩
  rw [← hbij.sum_comp]
  have hterm : ∀ k : ∀ i, Fin (2 * (d i).natAbs), discriminantWeight (isSymm_diagonal d) h (r k) =
      ∏ i, expPiI (((k i : ℕ) : ℚ) ^ 2 / (2 * d i)) := by
    intro k
    have hinv : ((diagonal d).map (Int.cast : ℤ → ℚ))⁻¹ = diagonal fun i => (d i : ℚ)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [diagonal_map (Int.cast_zero (R := ℚ)), diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (Int.cast_ne_zero.2 (hd i)))
    rw [discriminantWeight_mk, prod_expPiI, dualPairing, hinv, dotProduct, sum_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp [ratCastVec, mulVec_diagonal]
    field_simp
  rw [sum_congr rfl fun k _ => hterm k, ← Fintype.prod_sum
    fun i (t : Fin (2 * (d i).natAbs)) => expPiI (((t : ℕ) : ℚ) ^ 2 / (2 * d i))]
  refine prod_congr rfl fun i _ => ?_
  rw [← sum_expPiI_sq_div _ (hd i), Finset.sum_range]

/-- A congruence multiplies the sum by the size of its determinant. -/
theorem sum_discriminantWeight_congr {A W D : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    (hW : W.det ≠ 0) (hD : D.IsSymm) (hD0 : D.det ≠ 0) (hWD : Wᵀ * A * W = D)
    [Fintype (integralCokernel ((2 : ℤ) • A))] [Fintype (integralCokernel ((2 : ℤ) • D))] :
    ∑ x, discriminantWeight hD hD0 x = (W.det.natAbs : ℂ) * ∑ x, discriminantWeight hA h x := by
  classical
  have : Finite (integralCokernel (((2 : ℤ) • A) * W)) :=
    finite_integralCokernel (by rw [det_mul]; exact mul_ne_zero (det_two_smul_ne_zero h) hW)
  have : Fintype (integralCokernel (((2 : ℤ) • A) * W)) := Fintype.ofFinite _
  set e := discriminantWeight hD hD0
  let H : AddSubgroup (integralCokernel ((2 : ℤ) • D)) :=
    (((LinearMap.range ((2 : ℤ) • D).mulVecLin).mkQ.comp
      (Wᵀ * ((2 : ℤ) • A)).mulVecLin).toAddMonoidHom).range
  have hcast : D.map (Int.cast : ℤ → ℚ) =
      (W.map Int.cast)ᵀ * A.map Int.cast * W.map Int.cast := by
    rw [← hWD]
    rw [map_mul_intCast_rat, map_mul_intCast_rat, Matrix.transpose_map]
  have hDinv : (D.map (Int.cast : ℤ → ℚ))⁻¹ * (W.map Int.cast)ᵀ =
      (W.map Int.cast)⁻¹ * (A.map Int.cast)⁻¹ := by
    rw [hcast, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul _
      (by rw [det_transpose]; exact isUnit_det_map_intCast_rat hW), mul_one]
  have hpair : ∀ x w, dualPairing D x (Wᵀ *ᵥ w) =
      ratCastVec x ⬝ᵥ (W.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ((A.map Int.cast)⁻¹ *ᵥ ratCastVec w) := by
    intro x w
    rw [dualPairing, ratCastVec_mulVec, Matrix.transpose_map, mulVec_mulVec, hDinv, ← mulVec_mulVec]
  -- the pairing with the subgroup
  have hH : ∀ (x z : n → ℤ), dualPairing D x ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z) =
      2 * (ratCastVec x ⬝ᵥ (W.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratCastVec z) := by
    intro x z
    rw [← mulVec_mulVec, hpair, smul_mulVec, ← mulVec_smul, ratCastVec_mulVec,
      mulVec_mulVec _ _ (A.map _), nonsing_inv_mul _ (isUnit_det_map_intCast_rat h), one_mulVec,
      show ratCastVec ((2 : ℤ) • z) = (2 : ℚ) • ratCastVec z by
        ext i; simp [ratCastVec], mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hmap : ∀ y w, dualPairing D (Wᵀ *ᵥ y) (Wᵀ *ᵥ w) = dualPairing A y w := by
    intro y w
    rw [hpair, dualPairing, ratCastVec_mulVec, Matrix.transpose_map, mulVec_transpose,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_map_intCast_rat hW), one_mul]
  have heH : ∀ x ∈ H, e x = 1 := by
    rintro _ ⟨z, rfl⟩
    have hz : dualPairing D ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z) ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z) / 2 =
        2 * ((z ⬝ᵥ A *ᵥ z : ℤ) : ℚ) := by
      rw [← mulVec_mulVec, hmap, smul_mulVec, ← mulVec_smul, dualPairing_mulVec_right h,
        mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_comm (A *ᵥ z)]
      simp only [smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      ring
    exact (congrArg expPiI hz).trans (expPiI_two_mul _)
  have eAdd : ∀ x y : n → ℤ, e (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
      e (Submodule.Quotient.mk x) * e (Submodule.Quotient.mk y) * expPiI (dualPairing D x y) :=
    discriminantWeight_add hD hD0
  -- the complement is the image of `Wᵀ`
  let φ : integralCokernel (((2 : ℤ) • A) * W) →ₗ[ℤ] integralCokernel ((2 : ℤ) • D) :=
    Submodule.mapQ _ _ Wᵀ.mulVecLin (by
      rintro _ ⟨z, rfl⟩
      refine mem_range_mulVecLin.2 ⟨z, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec, ← hWD, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc])
  have hφ : ∀ y, φ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Wᵀ *ᵥ y) := fun y => rfl
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    rw [hφ, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 hx
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_range_mulVecLin.2 ⟨z, ?_⟩)
    have hWt : (Wᵀ).det ≠ 0 := by rwa [det_transpose]
    refine injective_mulVecLin hWt ?_
    simp only [mulVecLin_apply, mulVec_mulVec]
    rw [← hz, ← hWD, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hperp : ∀ x, (∀ h ∈ H, e (x + h) = e x * e h) ↔ x ∈ univ.image φ := by
    intro x
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    have hne : ∀ v, e (Submodule.Quotient.mk v) ≠ 0 := fun v h0 => by
      simpa [e, h0] using conj_discriminantWeight_mul hD hD0 (Submodule.Quotient.mk v)
    constructor
    · intro hx
      have hint : ∀ i, ∃ k : ℤ, (ratCastVec x ᵥ* (W.map (Int.cast : ℤ → ℚ))⁻¹) i = k := by
        intro i
        have hi : e (Submodule.Quotient.mk x +
            Submodule.Quotient.mk ((Wᵀ * ((2 : ℤ) • A)) *ᵥ Pi.single i 1)) = _ :=
          hx _ ⟨Pi.single i 1, rfl⟩
        rw [eAdd] at hi
        obtain ⟨k, hk⟩ := expPiI_eq_one_iff.1
          (mul_left_cancel₀ (mul_ne_zero (hne _) (hne _)) (hi.trans (mul_one _).symm))
        rw [hH, show ratCastVec (Pi.single i (1 : ℤ)) = Pi.single i (1 : ℚ) from
          funext fun j => by by_cases hji : j = i <;> simp [ratCastVec, hji],
          dotProduct_mulVec, dotProduct_single_one] at hk
        exact ⟨k, mul_left_cancel₀ two_ne_zero hk⟩
      choose y hy using hint
      refine mem_image.2 ⟨Submodule.Quotient.mk y, mem_univ _, ?_⟩
      rw [hφ]
      congr 1
      have hyx : (W.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ ratCastVec y = ratCastVec x := by
        rw [show ratCastVec y = ratCastVec x ᵥ* (W.map (Int.cast : ℤ → ℚ))⁻¹ from
            funext fun i => (hy i).symm,
          mulVec_transpose, vecMul_vecMul, nonsing_inv_mul _ (isUnit_det_map_intCast_rat hW), vecMul_one]
      rw [← Matrix.transpose_map, ← ratCastVec_mulVec] at hyx
      exact funext fun i => by simpa [ratCastVec] using congrFun hyx i
    · intro hx
      obtain ⟨x', -, hx'⟩ := mem_image.1 hx
      induction x' using Submodule.Quotient.induction_on with | H y => ?_
      rw [← hx', hφ]
      rintro _ ⟨z, rfl⟩
      show e (Submodule.Quotient.mk (Wᵀ *ᵥ y) +
        Submodule.Quotient.mk ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z)) = _
      rw [eAdd,
        show expPiI (dualPairing D (Wᵀ *ᵥ y) ((Wᵀ * ((2 : ℤ) • A)) *ᵥ z)) = 1 by
          rw [← mulVec_mulVec, hmap, smul_mulVec, ← mulVec_smul, dualPairing_mulVec_right h,
            dotProduct_smul, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
          exact expPiI_two_mul _,
        mul_one]
      rfl
  have : Fintype H := Fintype.ofFinite _
  have hmain := sum_mul_sum_conj_of_quadratic e (conj_discriminantWeight_mul hD hD0)
    (discriminantWeight_quadratic hD hD0) H
  rw [sum_congr rfl fun (x : H) _ => by rw [heH x x.2, map_one]] at hmain
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hmain
  rw [mul_comm] at hmain
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hmain,
    show (univ.filter fun x => ∀ h ∈ H, e (x + h) = e x * e h) = univ.image φ by
      ext x; simp only [mem_filter, mem_univ, true_and, hperp],
    sum_image hφinj.injOn]
  -- back to the cokernel of `2A`
  let π : integralCokernel (((2 : ℤ) • A) * W) →ₗ[ℤ] integralCokernel ((2 : ℤ) • A) :=
    Submodule.mapQ _ _ LinearMap.id (by
      rintro _ ⟨z, rfl⟩
      exact mem_range_mulVecLin.2 ⟨W *ᵥ z, by
        rw [mulVecLin_apply, mulVec_mulVec]⟩)
  have hπ : Function.Surjective π.toAddMonoidHom := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H y => exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hval : ∀ x, e (φ x) = discriminantWeight hA h (π x) := fun x => by
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    exact congrArg (fun q => expPiI (q / 2)) (hmap y y)
  rw [sum_congr rfl fun x _ => hval x]
  have hsum := card_mul_sum_comp π.toAddMonoidHom hπ (discriminantWeight hA h)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    natCard_integralCokernel (det_two_smul_ne_zero h), natCard_integralCokernel
      (by rw [det_mul]; exact mul_ne_zero (det_two_smul_ne_zero h) hW),
    det_mul, Int.natAbs_mul, Nat.cast_mul, mul_assoc] at hsum
  exact mul_left_cancel₀
    (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 (det_two_smul_ne_zero h))) hsum

theorem sum_discriminantWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    [Fintype (integralCokernel ((2 : ℤ) • A))] :
    ∑ x, discriminantWeight hA h x =
      (Real.sqrt (((2 : ℤ) • A).det.natAbs : ℕ) : ℂ) *
        cexp (Real.pi * I / 4 * (A.map (Int.cast : ℤ → ℝ)).signature) := by
  classical
  obtain ⟨P, d', hP, hd'⟩ :=
    exists_congr_diagonal (show (2 : ℚ) ≠ 0 by norm_num) (hA.map (Int.cast : ℤ → ℚ))
  obtain ⟨c, W, hc, hW⟩ := exists_smul_eq_map_intCast P
  change W.map (Int.cast : ℤ → ℚ) = (c : ℚ) • P at hW
  set D := Wᵀ * A * W with hDdef
  have hDdiag : D = diagonal fun i => D i i := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · have hmap : D.map (Int.cast : ℤ → ℚ) = ((c : ℚ) * c) • diagonal d' := by
        rw [hDdef, map_mul_intCast_rat, map_mul_intCast_rat, Matrix.transpose_map, hW,
          transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd']
      have hij' := congrFun (congrFun hmap i) j
      simp [hij] at hij'
      simp [hij, hij']
  have hWdet : W.det ≠ 0 := by
    have h1 : (W.det : ℚ) = (c : ℚ) ^ Fintype.card n * P.det := by
      rw [← det_smul, ← hW]; exact RingHom.map_det (Int.castRingHom ℚ) W
    exact_mod_cast fun h2 : (W.det : ℚ) = 0 =>
      mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hc)) hP (h1.symm.trans h2)
  generalize hd : (fun i => D i i) = d at hDdiag
  have hdet : (diagonal d).det = W.det * A.det * W.det := by
    rw [← hDdiag, hDdef, det_mul, det_mul, det_transpose]
  have hd0 : (diagonal d).det ≠ 0 := by rw [hdet]; exact mul_ne_zero (mul_ne_zero hWdet h) hWdet
  have := finite_integralCokernel (det_two_smul_ne_zero hd0)
  have : Fintype (integralCokernel ((2 : ℤ) • diagonal d)) := Fintype.ofFinite _
  have hkey := sum_discriminantWeight_congr hA h hWdet (isSymm_diagonal d) hd0
    (hDdef.symm.trans hDdiag)
  rw [sum_discriminantWeight_diagonal hd0, prod_mul_distrib, ← Complex.exp_sum,
    ← ofReal_prod] at hkey
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hWdet)) (hkey.symm.trans ?_)
  rw [← mul_assoc]
  congr 1
  · rw [← ofReal_natCast, ← ofReal_mul, ofReal_inj]
    rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) W.det.natAbs), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_prod _ (fun i _ => by positivity)]
    congr 1
    have habs : (∏ i, 2 * (d i).natAbs : ℕ) = W.det.natAbs ^ 2 * ((2 : ℤ) • A).det.natAbs := by
      rw [det_smul, prod_mul_distrib, prod_const, card_univ, Int.natAbs_mul, Int.natAbs_pow]
      have := congrArg Int.natAbsHom ((det_diagonal (d := d)).symm.trans hdet)
      simp only [map_prod, map_mul, Int.natAbsHom_apply] at this
      rw [this]
      norm_num
      ring
    exact_mod_cast habs
  · congr 1
    rw [← mul_sum]
    congr 1
    have hsig : (A.map (Int.cast : ℤ → ℝ)).signature = ∑ i, (d i).sign := by
      have ht : (Wᵀ).det ≠ 0 := by rwa [det_transpose]
      rw [Matrix.signature, ← posInertia_map_intCast_mul_mul_transpose hA Wᵀ ht,
        ← negInertia_map_intCast_mul_mul_transpose hA Wᵀ ht, transpose_transpose, ← hDdef,
        hDdiag, diagonal_map (Int.cast_zero (R := ℝ)), posInertia_diagonal, negInertia_diagonal,
        Fintype.card_subtype, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      simp only [Int.cast_pos, Int.cast_lt_zero, Nat.cast_sum, sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (d i) 0 with hi | hi | hi
      · simp [hi, hi.not_gt, Int.sign_eq_neg_one_of_neg hi]
      · simp [hi]
      · simp [hi, hi.not_gt, Int.sign_eq_one_of_pos hi]
    rw [hsig]
    push_cast
    rfl

end CatLib.IntegralForm
