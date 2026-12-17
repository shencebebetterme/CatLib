/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:11:44 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Integral
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.Symmetric.Integrality

/-! # Irrational braided near-integral categories have Fibonacci fusion

The divisibility N ∣ κ and the balancing bound κ FPdim(ρ) ≤ 2N leave
only N = κ = 1. The exceptional twist is a primitive fifth root.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
local notation "d" => (fun i : L => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : L => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (r : RibbonStructure C)
local notation "t" => twistScalar ℂ r
local notation "x" => ribbonSimpleDimensionOver ℂ r ρ
local notation "D" => fusionFPDim ℂ ρ.rep
local notation "F" => fusionGlobalFPDim (C := C) ℂ
include h


open CategoryTheory.Limits
variable (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include irr

theorem kappa_positive : 0 < κ := by
  by_contra! zero
  apply irr
  refine ⟨2*N, ?_⟩
  rw [h.global_real, h.fp_square, Nat.eq_zero_of_le_zero zero, Nat.cast_zero, zero_mul,
    add_zero, Int.cast_mul, Int.cast_ofNat, two_mul]

theorem central_of_irrational (i : L) (hi : i ≠ ρ) : (Z).mem i := by
  by_contra nt
  exact (h.kappa_positive irr).ne' (h.kappa_eq_zero hi nt)

omit h [Fintype L] in
theorem nonsymmetric_of_irrational : ¬ ∀ X Y : C, Centralizes X Y := by
  intro sym
  let : SymmetricCategory C := { symmetry := fun X Y => sym X Y }
  exact irr (IsIntegralFusion.isWeaklyIntegral ℂ (integral_of_symmetric (C := C)))

theorem exists_conjugation_to_fp (p : PivotalStructure C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (pivotalDimension ℂ p ρ.rep) = d ρ := by
  obtain ⟨σ,_,swap⟩ := h.swap_roots p irr
  rcases h.pivotal_root p with e | e
  · exact ⟨1,e⟩
  exact ⟨σ,add_right_cancel (swap.trans ((add_comm _ _).trans e).symm)⟩

theorem irrational_bound : (κ : ℝ) * D ≤ 2 * N := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  let s := ribbonOfSphericalPivot ℂ p hs
  obtain ⟨σ,eq⟩ := h.exists_conjugation_to_fp irr s.toBraidingTwist.toPivotal
  let u := twistScalar ℂ s ρ
  have e := congrArg σ (h.twist_relation s (h.central_of_irrational irr)
    (nonsymmetric_of_irrational irr))
  change σ (N * (u + u⁻¹)) = σ (-(κ : ℂ) * pivotalDimension ℂ s.toBraidingTwist.toPivotal ρ.rep) at e
  rw [map_mul, map_intCast, map_add, map_inv₀, map_mul, map_neg, map_natCast, eq] at e
  have tors : IsOfFinOrder u := twistScalar_isOfFinOrder ℂ s ρ (Vafa.simpleTwist_isOfFinOrder ℂ s ρ)
  obtain ⟨m,hm,hu⟩ := isOfFinOrder_iff_pow_eq_one.mp tors
  have norm : ‖σ u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hu, map_one] : σ u ^ m = 1) hm.ne'
  have bound : ‖σ u + (σ u)⁻¹‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_inv, norm, inv_one]
    norm_num
  have pos : 0 < (N : ℝ) := by exact_mod_cast h.mass_positive
  have a := congrArg Norm.norm e
  change ‖(N : ℂ) * _‖ = ‖-(κ : ℂ) * (D : ℂ)‖ at a
  rw [norm_mul, norm_mul, Complex.norm_intCast, abs_of_pos pos, norm_neg, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fusionFPDim_rep_pos ℂ ρ)] at a
  rw [← a, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left bound pos.le

theorem irrational_parameters : N = 1 ∧ κ = 1 := by
  have kp : 0 < (κ : ℤ) := by exact_mod_cast h.kappa_positive irr
  have le := Int.le_of_dvd kp (h.mass_dvd_kappa irr)
  have kr : (N : ℝ) ≤ κ := by exact_mod_cast le
  have np : 0 < (N : ℝ) := by exact_mod_cast h.mass_positive
  have pos := fusionFPDim_rep_pos ℂ ρ
  have le2 : D ≤ 2 := by
    apply le_of_mul_le_mul_left _ np
    rw [mul_comm _ (2 : ℝ)]
    exact (mul_le_mul_of_nonneg_right kr pos.le).trans (h.irrational_bound irr)
  have lt : (κ : ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    nlinarith [h.fp_square]
  have small : (κ : ℤ) < 2 := by exact_mod_cast lt
  have := h.mass_positive
  omega

theorem irrational_rank : Fintype.card L = 2 := by
  have eq := (h.irrational_parameters irr).1
  have minimum : ((univ.erase ρ).card : ℤ) ≤ N := by
    have ones : ((univ.erase ρ).card : ℤ) = ∑ _i ∈ univ.erase ρ, (1 : ℤ) := by simp
    rw [ones]
    apply sum_le_sum
    intro i hi
    have pos := fusionFPDim_rep_pos ℂ i
    rw [h.fusion_natural (mem_erase.mp hi).1] at pos
    have ne : 0 < n i := by dsimp only; exact_mod_cast pos
    exact one_le_pow₀ (by omega : 1 ≤ n i)
  have present : (univ.erase ρ).Nonempty := by
    obtain ⟨S,mem⟩ := h
    exact ⟨_,mem_erase.mpr ⟨(mem _).mp S.unit,mem_univ _⟩⟩
  have pos := card_pos.mpr present
  have count := card_erase_add_one (mem_univ ρ)
  rw [card_univ] at count
  omega

theorem irrational_dimension : D = Real.goldenRatio := by
  obtain ⟨one,one'⟩ := h.irrational_parameters irr
  have e := h.fp_square
  rw [one, one', Int.cast_one, Nat.cast_one, one_mul] at e
  have factor : (D - Real.goldenRatio) * (D * Real.goldenRatio + 1) = 0 := by
    linear_combination Real.goldenRatio * e - D * Real.goldenRatio_sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
    (add_pos (mul_pos (fusionFPDim_rep_pos ℂ ρ) Real.goldenRatio_pos) one_pos).ne')

theorem ordinary_unit {i : L} (ne : i ≠ ρ) : i = fusionUnitClass ℂ := by
  have count := card_erase_add_one (mem_univ ρ)
  rw [card_univ, h.irrational_rank irr] at count
  obtain ⟨S,mem⟩ := h
  exact card_le_one.mp (show (univ.erase ρ).card ≤ 1 by omega)
    i (mem_erase.mpr ⟨ne,mem_univ i⟩) _ (mem_erase.mpr ⟨(mem _).mp S.unit,mem_univ _⟩)

theorem fibonacci_square : Nonempty (ρ.rep ⊗ ρ.rep ≅ (𝟙_ C) ⊞ ρ.rep) := by
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  let := simple_rightDual ℂ ρ.rep
  obtain ⟨iso⟩ : Nonempty ((ρ.repᘁ : C) ≅ ρ.rep) :=
    SimpleClass.of_eq_iff.mp (sd.trans (SimpleClass.of_rep ρ).symm)
  apply fibonacci_tensor_square ℂ iso (h.irrational_dimension irr)
  intro i inv
  have ne : i ≠ ρ := by
    intro e
    subst i
    have eq := fusionFPDim_rep_of_invertible ℂ ρ inv
    rw [h.irrational_dimension irr] at eq
    have := Real.goldenRatio_sq
    rw [eq] at this
    norm_num at this
  exact h.ordinary_unit irr ne

theorem irrational_modular : r.IsModular ℂ := by
  apply r.isModular_of_isMugerNondegenerate ℂ
  apply (isMugerNondegenerate_iff ℂ).mpr
  intro i hi
  apply h.ordinary_unit irr
  intro e
  subst i
  exact nonsymmetric_of_irrational irr
    (h.exceptional_transparent_iff.mp ((transparent_iff_simple ℂ ρ.rep).mpr hi))

theorem fifth_root_twist : IsPrimitiveRoot (t ρ) 5 := by
  obtain ⟨one,one'⟩ := h.irrational_parameters irr
  have q := h.ribbon_quadratic r
  have e := h.twist_relation r (h.central_of_irrational irr) (nonsymmetric_of_irrational irr)
  rw [one, one', Int.cast_one, Nat.cast_one, one_mul] at q e
  have nz : t ρ ≠ 0 := (Vafa.twistUnit ℂ r ρ).ne_zero
  have b : t ρ * x + (t ρ ^ 2 + 1) = 0 := by
    linear_combination t ρ * e - mul_inv_cancel₀ nz
  have cyc : t ρ ^ 4 + t ρ ^ 3 + t ρ ^ 2 + t ρ + 1 = 0 := by
    linear_combination t ρ ^ 2 * q - (t ρ * x - (t ρ ^ 2 + 1) - t ρ) * b
  have pow5 : t ρ ^ 5 = 1 := by linear_combination (t ρ - 1) * cyc
  have ord : orderOf (t ρ) = 5 := by
    refine ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one pow5)).resolve_left ?_
    intro tr
    rw [orderOf_eq_one_iff.mp tr] at cyc
    norm_num at cyc
  exact ord ▸ IsPrimitiveRoot.orderOf (t ρ)

end CatLib.IsNearIntegralAt
