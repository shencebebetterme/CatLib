/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:32:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndicatorDivisor
public import CatLib.FusionCategory.Frobenius.PairRow490

/-! # Excluding the odd pair of FP dimensions 21 and 7 at index 49 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
open IntrinsicSphericalization
namespace Perron

theorem exclude490 {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (ex : f x = 21) (ey : f y = 7) (ev : pairEigenvalue x y = 1) : False := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs,hp⟩ := positive_spherical_of_pseudoUnitary (pseudoUnitary_of_weaklyIntegral weak)
  have oy := (odd_support two odd pair y).mpr (.inr rfl)
  have rev : piece C 1 y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C 1 x by rw [pair]; simp),pair,Set.pair_comm]
  have diff : f x ≠ f y := by rw [ex,ey]; norm_num
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  obtain ⟨sy⟩ := odd_pair_selfDual two rev oy (Ne.symm diff)
  have nx : x ≠ fusionUnitClass ℂ := fun e => odd (by rw [e,(γ).degree_unit])
  have ny : y ≠ fusionUnitClass ℂ := fun e => oy (by rw [e,(γ).degree_unit])
  let r (i : J) : ℤ := R x i
  let l (i : J) : ℤ := R y i
  let w (i : J) := r i-3*l i
  let t (i : J) := 3*r i+l i
  let v (i : J) := r i-2*l i
  have size : ∑ i : I, pivotalDimension ℂ p i.rep ^ 2 = 980 := by
    have eq : (∑ i : I, pivotalDimension ℂ p i.rep ^ 2) =
        ((fusionGlobalFPDim (C := C) ℂ : ℝ) : ℂ) := by
      simp only [p.dimension_eq_fpDim_of_positive hp,fusionGlobalFPDim,Complex.ofReal_sum,Complex.ofReal_pow]
      exact sum_congr (by ext; simp) (fun i _ => rfl)
    rw [eq,pair_fp_mass two ne pair,ex,ey]
    norm_num
  have dim (j : J) (hit : R x j ≠ 0 ∨ R y j ≠ 0) :
      pivotalDimension ℂ p j.rep.1 = 7 * (t j : ℂ) := by
    rw [(pair_dimensions two ne pair p hp j (odd_row_support two odd pair p hs j hit).1).1,
      ex,ey]
    unfold t r l
    push_cast
    ring
  obtain ⟨cx,cy⟩ := deviation_columns two odd ne pair sd p hs (a := 1) (b := 3)
    (by norm_num) (by rw [ev]; norm_num) (by rw [ex,ey]; norm_num)
  norm_num at cx cy
  have wr : ∑ i, w i*r i = 20 := by
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    unfold w r l
    push_cast
    exact cx
  have wl : ∑ i, w i*l i = -60 := by
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    unfold w r l
    push_cast
    linarith
  have ww : ∑ i, w i^2 = 200 := by
    simp_rw [show ∀ i, w i^2 = w i*r i - 3*(w i*l i) from fun i => by unfold w; ring]
    rw [sum_sub_distrib,← mul_sum,wr,wl]; norm_num
  have wv : ∑ i, w i*v i = 140 := by
    simp_rw [show ∀ i, w i*v i = w i*r i - 2*(w i*l i) from fun i => by unfold v; ring]
    rw [sum_sub_distrib,← mul_sum,wr,wl]; norm_num
  have tv : ∑ i, t i*v i = 980 := by
    have ax := (induction_moments p hs x nx).mass
    have ay := (induction_moments p hs y ny).mass
    rw [size,p.dimension_eq_fpDim_of_positive hp,show fusionFPDim ℂ x.rep = 21 from ex] at ax
    rw [size,p.dimension_eq_fpDim_of_positive hp,show fusionFPDim ℂ y.rep = 7 from ey] at ay
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℂ))
    rw [Int.cast_sum]
    apply mul_left_cancel₀ (by norm_num : (7 : ℂ) ≠ 0)
    calc
      _ = (∑ i : J, (R x i : ℂ)*pivotalDimension ℂ p i.rep.1) -
          2*(∑ i : J, (R y i : ℂ)*pivotalDimension ℂ p i.rep.1) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : R x j ≠ 0 ∨ R y j ≠ 0
        · rw [dim j h]
          unfold v r l
          push_cast
          ring
        push Not at h
        simp [v,r,l,h.1,h.2]
      _ = _ := by rw [ax,ay]; norm_num
  have vv : ∑ i, v i^2 = 196 := by
    apply mul_left_cancel₀ (by decide : (10 : ℤ) ≠ 0)
    rw [mul_sum]
    simp_rw [show ∀ i, 10*v i^2 = t i*v i + 7*(w i*v i) from fun i => by unfold v t w; ring]
    rw [sum_add_distrib,← mul_sum,tv,wv]; norm_num
  have dv : ∀ i, (49 : ℤ) ∣ v i*t i := by
    refine force490 (R x) (R y) ?_ ?_ ww vv wv
    · intro i hi
      obtain ⟨j,ne,h⟩ := (odd_row_support two odd pair p hs i (.inl hi)).2
      exact ⟨j,ne,h x,h y⟩
    intro i hi
    have z := class_link_row two odd ne pair sd p hs hp (A := 3) (B := 1) (d := 7)
      (by decide) (by decide) (by decide) (by rw [ex]; norm_num) (by rw [ey]; norm_num)
      (by rw [ev]; norm_num) i hi
    norm_num at z
    exact z
  have div := pair_indicator_divisor p hs nx ny 2 343 (by
    intro i
    by_cases h : R x i ≠ 0 ∨ R y i ≠ 0
    · rw [dim i h]
      obtain ⟨b,hb⟩ := dv i
      have ec := congrArg (fun z : ℤ => (z : ℂ)) hb
      unfold v r l at ec
      push_cast at ec ⊢
      convert isIntegral_intCast b using 1
      linear_combination ec / 49
    push Not at h
    simp [h.1,h.2,isIntegral_zero])
  rw [size] at div
  have sign (z : ℂ) (h : z = 1 ∨ z = -1) : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ z = a := by
    rcases h with h|h
    · exact ⟨1,Or.inl rfl,by simp [h]⟩
    exact ⟨-1,Or.inr rfl,by simp [h]⟩
  obtain ⟨a,ha,sx⟩ := sign _ (secondIndicator_selfDual p x.rep sd)
  obtain ⟨b,hb,sy'⟩ := sign _ (secondIndicator_selfDual p y.rep sy)
  rw [sx,sy'] at div
  have bad := int_div_of_integral (b := 343) (a := 980*(a-2*b)) (by decide) (by
    push_cast at div ⊢
    exact div)
  omega

end Perron
end CatLib.Frobenius.Tower
