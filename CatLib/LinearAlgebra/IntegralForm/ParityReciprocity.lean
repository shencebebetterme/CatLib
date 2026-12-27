/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.DiscriminantSum
public import CatLib.LinearAlgebra.IntegralForm.ParityPhase
public import CatLib.LinearAlgebra.IntegralForm.LinkingPairing

/-! # Reciprocity for binary quadratic Gauss sums

Character orthogonality on the discriminant of twice the lattice relates
the binary quadratic sum to its dual on the cokernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralForm

open Finset Matrix Complex
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `exp (2πi y A⁻¹ y)` on the cokernel of `A`. -/
def linkingWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) : integralCokernel A → ℂ :=
  Quotient.lift (fun y => expPiI (2 * dualPairing A y y)) fun y y' hyy' => by
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.quotientRel_def _).1 hyy')
    obtain rfl : y = y' + A *ᵥ z := by rw [hz, add_sub_cancel]
    show expPiI _ = expPiI _
    rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right,
      dualPairing_comm hA (A *ᵥ _) y', dualPairing_mulVec_right h, dualPairing_mulVec_right h,
      ← mul_one (expPiI (2 * dualPairing A y' y')),
      ← expPiI_two_mul (2 * (y' ⬝ᵥ z) + z ⬝ᵥ A *ᵥ z), ← AddChar.map_add_eq_mul,
      dotProduct_comm (A *ᵥ z) z]
    congr 1
    push_cast
    ring

theorem linkingWeight_mk {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0) (y : n → ℤ) :
    linkingWeight hA h (Submodule.Quotient.mk y) = expPiI (2 * dualPairing A y y) := rfl

/-- The sum of `i ^ (v A v)` over the vectors modulo two is `(√2)ⁿ exp (πi σ / 4) / √|det A|`
times the conjugate of the sum of `exp (2πi y A⁻¹ y)` over the cokernel. -/
theorem sum_parityWeight {A : Matrix n n ℤ} (hA : A.IsSymm) (h : A.det ≠ 0)
    [Fintype (integralCokernel A)] :
    quadraticGaussSum 2 I A =
      (Real.sqrt 2 : ℂ) ^ Fintype.card n * cexp (Real.pi * I / 4 * (A.map (Int.cast : ℤ → ℝ)).signature) *
        (Real.sqrt (A.det.natAbs : ℕ) : ℂ)⁻¹ * conj (∑ y, linkingWeight hA h y) := by
  classical
  change (∑ v : n → ZMod 2, parityWeight A (parityVec v)) = _
  have := finite_integralCokernel (det_two_smul_ne_zero h)
  have : Fintype (integralCokernel ((2 : ℤ) • A)) := Fintype.ofFinite _
  set e := discriminantWeight hA h
  let κ : integralCokernel A →ₗ[ℤ] integralCokernel ((2 : ℤ) • A) :=
    Submodule.mapQ _ _ ((2 : ℤ) • LinearMap.id) (by
      rintro _ ⟨z, rfl⟩
      exact mem_range_mulVecLin.2 ⟨z, by rw [smul_mulVec]; rfl⟩)
  have hκ : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H y => ?_
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_range_mulVecLin.2 ⟨z, ?_⟩)
    exact smul_right_injective (n → ℤ) (two_ne_zero (α := ℤ)) ((smul_mulVec _ _ _).symm.trans hz)
  let K := κ.toAddMonoidHom.range
  let ψ : (n → ZMod 2) → integralCokernel ((2 : ℤ) • A) :=
    fun v => Submodule.Quotient.mk (A *ᵥ parityVec v)
  have hψinj : Function.Injective ψ := by
    intro v v' hv
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.eq _).1 hv)
    have hvz : parityVec v = parityVec v' + (2 : ℤ) • z := by
      refine injective_mulVecLin h ?_
      simp only [mulVecLin_apply, mulVec_add, mulVec_smul, ← smul_mulVec, hz, add_sub_cancel]
    rw [← parityRed_parityVec v, hvz, parityRed_add_two_smul, parityRed_parityVec]
  have hne : ∀ v, e (Submodule.Quotient.mk v) ≠ 0 := fun v h0 => by
    simpa [e, h0] using conj_discriminantWeight_mul hA h (Submodule.Quotient.mk v)
  have eAdd : ∀ x y : n → ℤ, e (Submodule.Quotient.mk x + Submodule.Quotient.mk y) =
      e (Submodule.Quotient.mk x) * e (Submodule.Quotient.mk y) * expPiI (dualPairing A x y) :=
    discriminantWeight_add hA h
  have hperp : ∀ x, (∀ k ∈ K, e (x + k) = e x * e k) ↔ x ∈ univ.image ψ := by
    intro x
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    constructor
    · intro hx
      obtain ⟨z, hzx⟩ := mem_range_mulVecLin.mp (mem_range_of_dualPairing_integral hA h x (by
        intro y
        have hi : e (Submodule.Quotient.mk x +
            Submodule.Quotient.mk ((2 : ℤ) • y)) = _ :=
          hx _ ⟨Submodule.Quotient.mk y, rfl⟩
        rw [eAdd] at hi
        obtain ⟨k, hk⟩ := expPiI_eq_one_iff.1
          (mul_left_cancel₀ (mul_ne_zero (hne _) (hne _)) (hi.trans (mul_one _).symm))
        rw [dualPairing_smul_right, Int.cast_ofNat] at hk
        exact ⟨k, (mul_left_cancel₀ two_ne_zero hk).symm⟩))
      obtain ⟨w, hw⟩ := exists_eq_parityVec_add z
      refine mem_image.2 ⟨parityRed z, mem_univ _,
        (Submodule.Quotient.eq _).2 (mem_range_mulVecLin.2 ⟨-w, ?_⟩)⟩
      rw [← hzx]
      generalize parityRed z = v at hw ⊢
      subst hw
      rw [mulVec_add, mulVec_smul, smul_mulVec, mulVec_neg, smul_neg]
      abel
    · intro hx
      obtain ⟨v, -, hv⟩ := mem_image.1 hx
      rw [← hv]
      rintro _ ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | H y => ?_
      show e (Submodule.Quotient.mk (A *ᵥ parityVec v) + Submodule.Quotient.mk ((2 : ℤ) • y)) = _
      rw [eAdd,
        show expPiI (dualPairing A (A *ᵥ parityVec v) ((2 : ℤ) • y)) = 1 by
          rw [dualPairing_comm hA, dualPairing_mulVec_right h, smul_dotProduct, smul_eq_mul,
            Int.cast_mul, Int.cast_ofNat]
          exact expPiI_two_mul _,
        mul_one]
      rfl
  have : Fintype K := Fintype.ofFinite _
  have hmain := sum_mul_sum_conj_of_quadratic e (conj_discriminantWeight_mul hA h)
    (discriminantWeight_quadratic hA h) K
  let q : integralCokernel A ≃ K :=
    Equiv.ofBijective (fun y => ⟨κ y, y, rfl⟩)
      ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have hlink : ∑ k : K, conj (e k) = conj (∑ y, linkingWeight hA h y) := by
    rw [map_sum, ← q.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    refine congrArg conj (congrArg expPiI ?_)
    show dualPairing A ((2 : ℤ) • y) ((2 : ℤ) • y) / 2 = 2 * dualPairing A y y
    rw [two_smul, dualPairing_add_left, dualPairing_add_right]
    ring
  have hcard : Fintype.card K = A.det.natAbs := by
    rw [← Fintype.card_congr q, ← Nat.card_eq_fintype_card, natCard_integralCokernel h]
  have hval : ∀ v, e (ψ v) = parityWeight A (parityVec v) := fun v => by
    rw [parityWeight_eq_expPiI]
    refine congrArg expPiI ?_
    rw [dualPairing_mulVec_right h, dotProduct_comm]
  rw [hlink, sum_discriminantWeight hA h, hcard,
    show (univ.filter fun x => ∀ k ∈ K, e (x + k) = e x * e k) = univ.image ψ by
      ext x; simp only [mem_filter, mem_univ, true_and, hperp],
    sum_image hψinj.injOn, sum_congr rfl fun v _ => hval v] at hmain
  have hdet : (0 : ℝ) < (A.det.natAbs : ℕ) := by exact_mod_cast Int.natAbs_pos.2 h
  have hsqrt : (Real.sqrt (A.det.natAbs : ℕ) : ℂ) * Real.sqrt (A.det.natAbs : ℕ) =
      (A.det.natAbs : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hdet.le, ofReal_natCast]
  have hne0 : (Real.sqrt (A.det.natAbs : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hdet).ne'
  have h2 : Real.sqrt (((2 : ℤ) • A).det.natAbs : ℕ) =
      Real.sqrt 2 ^ Fintype.card n * Real.sqrt (A.det.natAbs : ℕ) := by
    have h2n : Real.sqrt ((2 : ℝ) ^ Fintype.card n) = Real.sqrt 2 ^ Fintype.card n := by
      rw [← card_univ, ← prod_const, ← prod_const, Real.sqrt_prod _ (fun _ _ => by norm_num)]
    rw [det_smul, Int.natAbs_mul, Int.natAbs_pow, Nat.cast_mul, Nat.cast_pow,
      Real.sqrt_mul (by positivity)]
    norm_num [h2n]
  rw [h2, ofReal_mul, ofReal_pow, ← hsqrt] at hmain
  refine mul_left_cancel₀ (mul_ne_zero hne0 hne0) (hmain.symm.trans ?_)
  field_simp

end CatLib.IntegralForm
