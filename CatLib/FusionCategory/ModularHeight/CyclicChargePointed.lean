/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:48:34 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicChargeArithmetic
public import CatLib.Modular.HigherGaussGalois

/-! # A primitive eighth-root charge forces pointedness in dimension four

In the rank-three case the automorphism with exponent five moves the
vacuum because it negates √2. Its square fixes the charge, so the twist
of the image of the vacuum is one. The two Gauss sums then contradict
the unit norm of the third twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter
open Ising (ζ)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Witt.Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
local notation "L" => SimpleClass X.C
local notation "u" => fusionUnitClass (C := X.C) ℂ
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "z" => (ζ ^ 2)⁻¹

theorem charge_gauss (hr : PositiveRibbon r) (h : multiplicativeCentralCharge r = z)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    (∑ i : L, t i * d i ^ 2) = 2 * z := by
  rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)] at h
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)] at dim
  change (∑ i : L, fusionFPDim ℂ i.rep ^ 2) = 4 at dim
  unfold PositiveRibbon at hr
  have sq : Real.sqrt 4 = 2 := by norm_num
  simp only [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, dim, sq, Complex.ofReal_ofNat] at h
  simp only [hr,mul_comm (2 : ℂ)]
  exact (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h

/-- Squared Galois action on the charge detects twists of the Galois orbit
of the unit when all squared dimensions are rational. -/
theorem moved_vacuum (σ : ℂ ≃+* ℂ) (neg : σ z = -z)
    (gauss : (∑ i : L, t i * d i ^ 2) = 2 * z)
    (total : (∑ i : L, d i ^ 2) = 4)
    (rational : ∀ i : L, σ (d i ^ 2) = d i ^ 2) :
    ∃ π : Equiv.Perm L, (∀ i x, σ (S i x / d i) = S (π i) x / d (π i)) ∧
      (∀ i, d (π i) ^ 2 = d i ^ 2) ∧ t (π u) = 1 := by
  have hm := r.isModular_iff_isMugerNondegenerate.mpr X.nd
  obtain ⟨π,move,ratios⟩ := ribbon_galois_twist_ratios r hm σ
  have weight (i : L) : d (π i) ^ 2 = d i ^ 2 := by
    have n := galois_normalized_weight r hm σ π move i
    rw [total,map_div₀,rational,map_ofNat] at n
    exact (div_left_inj' (by norm_num : (4 : ℂ) ≠ 0)).mp n.symm
  refine ⟨π,move,weight,?_⟩
  have ratio (i : L) : σ (σ (t i)) * t (π u) = t (π i) := by
    have e := ratios i u
    rw [twistScalar_vacuum_over, div_one] at e
    exact (eq_div_iff (Vafa.twistUnit ℂ r (π u)).ne_zero).mp e
  have a := congrArg (fun x => σ (σ x)) gauss
  simp only [map_sum,map_mul,map_ofNat,neg,map_neg,neg_neg,rational] at a
  have b := gauss
  rw [← Equiv.sum_comp π] at b
  have eq (i : L) : t (π i) * d (π i)^2 = σ (σ (t i)) * d i ^ 2 * t (π u) := by
    rw [weight,← ratio,mul_right_comm]
  simp only [eq,← Finset.sum_mul,a] at b
  have nz : (2:ℂ) * z ≠ 0 := mul_ne_zero (by norm_num)
    (inv_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)))
  exact mul_left_cancel₀ nz (b.trans (mul_one _).symm)

theorem pointed_of_negative_eighth (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r = z)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    IsPointedTensorCategory (C := X.C) := by
  by_contra np
  obtain ⟨σ,root,neg,_⟩ := fifth_power
  have gauss := charge_gauss (X := X) hr h dim
  unfold PositiveRibbon at hr
  have du : d u = 1 := by
    rw [hr, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Complex.ofReal_one]
  have total : (∑ i : L, d i ^ 2) = 4 := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)] at dim
    change (∑ i : L, fusionFPDim ℂ i.rep ^ 2) = 4 at dim
    simp only [hr, ← Complex.ofReal_pow,← Complex.ofReal_sum,
      dim,Complex.ofReal_ofNat]
  have rational (i : L) : σ (d i ^ 2) = d i ^ 2 := by
    rw [hr, ← Complex.ofReal_pow]
    rcases FusionGrading.simple_sq_of_prime_square Nat.prime_two (C := X.C)
        (by norm_num; exact dim) i with hi | hi <;> simp [hi,map_ofNat]
  obtain ⟨π,move,weight,tw⟩ := moved_vacuum (X := X) σ neg gauss total rational
  have b : ∃ i : L, d i = (Real.sqrt 2 : ℂ) := by
    by_contra! bad
    apply np
    intro Y hy
    let i := SimpleClass.of Y
    rcases FusionGrading.simple_sq_of_prime_square Nat.prime_two (C := X.C)
        (by norm_num; exact dim) i with hi | hi
    · exact (tensorInvertible_of_fusionFPDim_sq ℂ i hi).of_iso (SimpleClass.repOfIso Y)
    · norm_num at hi
      exact (bad i (by rw [hr,← hi,Real.sqrt_sq (fusionFPDim_rep_pos ℂ i).le])).elim
  obtain ⟨b,hb⟩ := b
  have db : d b ^ 2 = 2 := by rw [hb,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have a : π u ≠ u := by
    intro fixed
    have p := move u b
    rw [fixed,du,div_one,sMatrix_vacuum_over] at p
    change σ (d b) = d b at p
    rw [hb,root] at p
    have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
    exact nz (by linear_combination -p / 2)
  have bu : b ≠ u := by intro e; rw [e,du] at db; norm_num at db
  have ab : π u ≠ b := by
    intro e
    have w := weight u
    rw [e,db,du] at w
    norm_num at w
  have all : (Finset.univ : Finset L) = {u,π u,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,FusionGrading.rank_of_four_nonpointed dim np]
    simp [a.symm,bu.symm,ab]
  rw [all,Finset.sum_insert (by simp [a.symm,bu.symm]),
    Finset.sum_insert (by simp [ab]),Finset.sum_singleton,twistScalar_vacuum_over,tw,
    weight,du,db] at gauss
  exact charge_neq_unit_plus_root σ neg (inv_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)))
    (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    (by linear_combination gauss / 2)

end CatLib.ModularHeight
