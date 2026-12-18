/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:28:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairPrime

/-! # Excluding two-label components by the center class equation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
open IntrinsicSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C
local notation "F" => fusionBasedRingData (C := C) ℂ
local notation "T" => BasedRingData.upperCentralSeries (F)

theorem odd_pair_selfDual {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (pair : piece C 1 x = {x,y})
    (odd : (γ).degree x ≠ 1) (diff : f x ≠ f y) : Nonempty (x.rep ≅ x.repᘁ) := by
  have hu : (F).basis (fusionUnitClass ℂ) = 1 := fusionClassBasis_unit ℂ
  have od : (γ).degree (fusionDualClass ℂ x) ≠ 1 := by
    intro e
    have eq := (γ).mul_degree x (fusionDualClass ℂ x) (fusionUnitClass ℂ)
      (((F).coeff_dual_unit hu x).trans_ne one_ne_zero)
    rw [(γ).degree_unit,e,mul_one] at eq
    exact odd eq.symm
  have h := ((odd_support two odd pair _).mp od).resolve_right
    (fun e => diff ((f_dual x).symm.trans (congrArg f e)))
  let := simple_rightDual ℂ x.rep
  let r : (fusionDualClass ℂ x).rep ≅ (x.repᘁ : C) := SimpleClass.repOfIso _
  exact ⟨eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ r⟩

theorem odd_pair_mass {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y}) :
    mass f (T 1) = f x ^ 2 + f y ^ 2 := by
  let := fusionUniversalGradingGroup_finite ℂ C
  let := Fintype.ofFinite (fusionUniversalGradingGroup ℂ C)
  have hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
  have eq := pair_fp_mass two ne pair
  rw [fusionGlobalFPDim_eq_basedRing,(F).globalFPDim_eq_card_mul_neutral (γ) hu
    (fusionUniversalGrading_faithful ℂ C),← Nat.card_eq_fintype_card,two,Nat.cast_ofNat] at eq
  rw [← mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0) eq,mass,BasedRingData.componentFPDim,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have iff : (γ).degree i = 1 ↔ i ∈ T 1 := (F).universalDegree_eq_one_iff hu i
  rw [iff,f,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  rfl

theorem odd_of_pair_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (γ).degree x ≠ 1 := by
  intro h
  have u : piece C 1 (fusionUnitClass ℂ) = {x,y} := by
    rw [← pair,first_piece,first_piece,(γ).degree_unit,h]
  apply fail
  apply divisibility_of_stage_le_three (n := 1) _ s x.rep (s x)
  rw [u]
  refine le_trans (card_le_card (t := {x,y}) ?_) ?_
  · intro i hi
    simp only [mem_filter,mem_univ,true_and,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    exact mem_insert.mpr (hi.imp_right mem_singleton.mpr)
  rw [card_pair ne]
  decide

theorem of_pair_cleared (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    {A B g : ℕ} (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (hx : f x ^ 2 = (A^2*g : ℕ)) (hy : f y ^ 2 = (B^2*g : ℕ)) (dv : A^2 ∣ 4*g) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨m,hm⟩ := dv
  have pu := pseudoUnitary_of_weaklyIntegral weak
  obtain ⟨s₀,h₀⟩ := pu
  rw [intrinsicDimension_eq_sum] at h₀
  rw [intrinsicDimension_eq_sum,h₀,pair_fp_mass two ne pair,squaredNorm_eq_fpDim_sq (pseudoUnitary_of_weaklyIntegral weak),
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_div]
  have ar : (2 * (f x ^ 2 + f y ^ 2))^2 / f x ^ 2 = ((m * (A^2+B^2)^2 : ℕ) : ℝ) := by
    have nz := (sq_pos_of_pos (pos x)).ne'
    rw [div_eq_iff nz,hx,hy]
    have h : 4*(g : ℝ) = (A : ℝ)^2 * m := by exact_mod_cast hm
    push_cast
    linear_combination (g : ℝ) * ((A : ℝ)^2 + B^2)^2 * h
  change IsIntegral ℤ (((2 * (f x ^ 2 + f y ^ 2))^2 / f x ^ 2 : ℝ) : ℂ)
  rw [ar,Complex.ofReal_natCast]
  exact isIntegral_natCast _

/-- A prime sum of squares excludes a failure at the larger label when
the common factor of squared dimensions is smaller than that prime. -/
theorem of_prime_pair (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (odd : (γ).degree x ≠ 1)
    {A B g : ℕ} (pb : 0 < B) (ba : B < A) (pg : 0 < g)
    (cop : A.Coprime B) (prime : (A^2+B^2).Prime) (small : g < A^2+B^2)
    (hx : f x ^ 2 = (A^2*g : ℕ)) (hy : f y ^ 2 = (B^2*g : ℕ)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  have pa : 0 < A := by omega
  have diff : f x ≠ f y := by
    intro eq
    rw [eq,hy] at hx
    have h : B^2*g = A^2*g := by exact_mod_cast hx
    nlinarith [Nat.eq_of_mul_eq_mul_right pg h]
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  have weak : IsWeaklyIntegralFusion (C := C) ℂ :=
    ⟨((2*(A^2*g+B^2*g) : ℕ) : ℤ),by rw [pair_fp_mass two ne pair,hx,hy]; push_cast; rfl⟩
  by_contra fail
  obtain ⟨n,mem,_,ev,_⟩ := pair_index_of_failure s two odd ne pair sd weak _ _ hx hy fail
  have ng := small_prime_index pg cop prime small mem
  rw [ng,Nat.mul_div_cancel _ pg] at ev
  have w := class_witness two odd ne pair sd weak pa pb pg (by decide : 0 < 1) hx hy
    (by rw [mul_one]; exact ev)
  exact fail (of_pair_cleared s two ne pair weak hx hy
    (class_witness_prime pb ba prime pg small.le w))

theorem first_pair_bound (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    190 ≤ mass f (T 1) := by
  have odd := odd_of_pair_failure s ne pair fail
  rcases pair_stage_gap s weak (by rw [two]; decide) ne pair fail with lo | ⟨size,part,_⟩
  · exact lo
  have mass := odd_pair_mass two ne pair
  have rel := pair_partial ne pair
  rw [part,← mass,size] at rel
  have X : f x ^ 2 = 108 := by linarith
  have Y : f y ^ 2 = 48 := by linarith
  exfalso
  exact fail (of_prime_pair s two ne pair odd (A := 3) (B := 2) (g := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num; exact X) (by norm_num; exact Y))

end Perron
end CatLib.Frobenius.Tower
