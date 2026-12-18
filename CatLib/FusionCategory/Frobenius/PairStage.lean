/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:10:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixingArithmetic
public import CatLib.FusionCategory.Frobenius.PairLagrange

/-! # A uniform lower bound for a two-label obstruction

The dimension tested here is that of the acting stage, even when the
generator orbit splits several times before becoming a pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

namespace Perron
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "U" n:arg => (univ.filter (· ∈ T n))

local notation "d" => IntrinsicSphericalization.simpleDimension C

theorem weak_partial_nat (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (n : ℕ) (x y : I) : ∃ m : ℕ, partialDimension (T (n+1)) x y = m := by
  refine ⟨∑ a ∈ U (n+1), ⌊f a⌋₊ * fusionMultiplicity ℂ a.rep x.rep y.rep,?_⟩
  rw [partialDimension,Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨t,ht⟩ := weak_stage_nat weak (mem_filter.mp ha).2
  simp [ht,N]

theorem pair_stage_gap (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    190 ≤ mass f (T (n+1)) ∨
      (mass f (T (n+1)) = 156 ∧ partialDimension (T (n+1)) x x = 108 ∧
        ∃ a : I, a ∈ T (n+1) ∧ f a = 12 ∧ (B).Occurs a x y ∧
        ∃ S : ClosedSimpleClasses ℂ C, S.mem = {b ∈ T (n+1) | b ≠ a} ∧ S.fpDim = 12) := by
  let M := mass f (T (n+1))
  have mp : 0 < M := sum_pos (fun i _ => sq_pos_of_pos (pos i))
    ⟨fusionUnitClass ℂ,mem_filter.mpr ⟨mem_univ _,(closed_stage (B) _).unit
      (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp)⟩⟩
  have pair' : piece C (n+1) y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C (n+1) x by rw [pair]; simp),pair,Set.pair_comm]
  obtain ⟨X,hx⟩ := weak_partial_nat weak n x x
  obtain ⟨Y,hy⟩ := weak_partial_nat weak n y y
  obtain ⟨R,hr⟩ := weak_partial_nat weak n x y
  have a := pair_partial ne pair
  have b := pair_partial ne.symm pair'
  rw [hx] at a
  rw [hy,add_comm (f y ^ 2)] at b
  have px := pos x
  have py := pos y
  have hm : M = (X : ℝ) + Y := by
    apply mul_right_cancel₀ (show f x ^ 2 + f y ^ 2 ≠ 0 by positivity)
    rw [add_mul,a,b,mul_add]
  have posX : 0 < X := by
    have e : 0 < (X : ℝ) * (f x ^ 2 + f y ^ 2) := a.symm ▸ mul_pos mp (sq_pos_of_pos px)
    exact_mod_cast pos_of_mul_pos_left e (by positivity)
  have posY : 0 < Y := by
    have e : 0 < (Y : ℝ) * (f x ^ 2 + f y ^ 2) := b.symm ▸ mul_pos mp (sq_pos_of_pos py)
    exact_mod_cast pos_of_mul_pos_left e (by positivity)
  obtain ⟨_,dx,cs,sq⟩ := mixing_bounds ne pair hx hm
  obtain ⟨le,dy,_⟩ := mixing_bounds ne.symm pair' hy (hm.trans (add_comm ..))
  rw [mixing_symm _ y x] at le dy
  rw [hr] at sq
  have size : mass f (T (n+1)) = ↑(X+Y) := by rw [Nat.cast_add]; exact hm
  suffices X+Y = 130 ∨ X+Y = 143 ∨ (X+Y = 156 ∧ X = 108) ∨ 190 ≤ X+Y by
    by_cases large : 190 ≤ X+Y
    · left; rw [size]; exact_mod_cast large
    obtain ⟨t,lo,lt,dv,a,ha,ht,mix,S,labels,order⟩ :=
      pair_lagrange s weak even ne pair fail size (by omega)
    have hi : t ≤ 12 := by
      have upper : X+Y ≤ 156 := by omega
      nlinarith
    have key : X+Y = 156 ∧ X = 108 ∧ t = 12 := by
      rcases this with h|h|h|h
      · rw [h] at dv lt
        exfalso
        interval_cases t <;> revert dv <;> decide
      · rw [h] at dv lt
        exfalso
        interval_cases t <;> revert dv <;> decide
      · rw [h.1] at dv
        refine ⟨h.1,h.2,?_⟩
        interval_cases t <;> revert dv <;> decide
      exact (large h).elim
    rw [key.1] at size order
    rw [key.2.2] at ht order
    rw [key.2.1] at hx
    norm_num at size order ht hx
    exact .inr ⟨size,hx,a,ha,ht,mix,S,labels,order⟩
  apply mixing_small_values (R := R) posX posY (by exact_mod_cast sq) le dx dy cs
  · rintro ⟨z,hz⟩
    apply fail
    apply of_partial_dimension (n+1) (RingEquiv.refl ℂ) _ s x
    · have hv : M^2 / partialDimension (T (n+1)) x x = z := by
        rw [hm,hx,div_eq_iff (by positivity),mul_comm]
        exact_mod_cast hz
      rw [show mass f (T (n+1)) = M from rfl,hv]
      exact isIntegral_natCast _
    intro i _
    rw [RingEquiv.refl_apply,← norm_eq C s,squaredNorm_eq_fpDim_sq
      (pseudoUnitary_of_weaklyIntegral weak)]
    rfl
  · rintro ⟨z,hz⟩
    apply fail
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp even
    apply of_graded_ratio s ne pair
    apply IsIntegral.of_pow (by decide : 0 < 2)
    have ar : (2 : ℝ)^2 * (f y ^ 2 / f x ^ 2) = z := by
      rw [← mul_div_assoc,div_eq_iff (by positivity)]
      have h : (4 : ℝ)*Y = X*(z : ℝ) := by exact_mod_cast hz
      apply mul_right_cancel₀ mp.ne'
      unfold M
      linear_combination (f x ^ 2 + f y ^ 2)*h + (z : ℝ)*a - 4*b
    have pu := pseudoUnitary_of_weaklyIntegral weak
    rw [mul_pow,div_pow,← norm_eq C s,← norm_eq C s,squaredNorm_eq_fpDim_sq pu,
      squaredNorm_eq_fpDim_sq pu,hk,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_comm ((2 : ℂ)^2),
      mul_assoc]
    have hc := congrArg Complex.ofReal ar
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_div,
      Complex.ofReal_natCast,f] at hc
    rw [hc]
    exact ((isIntegral_natCast k).pow _).mul (isIntegral_natCast z)

theorem pair_stage_bound (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    156 ≤ mass f (T (n+1)) := by
  rcases pair_stage_gap s weak even ne pair fail with h | ⟨h,_⟩ <;> linarith

theorem of_small_pair_stage (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (small : mass f (T (n+1)) < 156) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  exact small.not_ge (pair_stage_bound s weak even ne pair fail)

end Perron
end CatLib.Frobenius.Tower
