/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:01:20 +08:00
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # Probability densities for weighted finite ℓᵖ norms

The parameter `a` is the reciprocal of the exponent. At `a = 0` the
norm is the maximum. Expressing the norm by densities gives dual
tests and handles the endpoints of interpolation without limits.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset
open scoped Classical
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]

def lp (w : I → ℝ) (a : ℝ) (f : I → E) : ℝ :=
  if a = 0 then ‖f‖ else (∑ i, w i * ‖f i‖ ^ a⁻¹) ^ a

def Density (w d : I → ℝ) : Prop := (∀ i, 0 ≤ d i) ∧ ∑ i, w i * d i ≤ 1

theorem lp_zero (w : I → ℝ) (f : I → E) : lp w 0 f = ‖f‖ := ite_eq_left rfl

theorem lp_one (w : I → ℝ) (f : I → E) : lp w 1 f = ∑ i, w i * ‖f i‖ := by
  simp [lp]

variable {w : I → ℝ} (hw : ∀ i, 0 < w i)
include hw

theorem lp_nonneg (a : ℝ) (f : I → E) : 0 ≤ lp w a f := by
  unfold lp
  split
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)) _

theorem lp_pos (a : ℝ) {f : I → E} (hf : f ≠ 0) : 0 < lp w a f := by
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := Function.ne_iff.mp hf
  unfold lp
  split
  · exact norm_pos_iff.mpr hf
  · exact Real.rpow_pos_of_pos (sum_pos' (fun j _ =>
      mul_nonneg (hw j).le (Real.rpow_nonneg (norm_nonneg _) _))
      ⟨i,mem_univ _,mul_pos (hw i) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _)⟩) _

theorem density_eq {a : ℝ} (ha : 0 < a) {f : I → E} (hf : f ≠ 0) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i, w i * d i = 1 ∧
      ∀ i, ‖f i‖ = lp w a f * (d i) ^ a := by
  let s := ∑ i, w i * ‖f i‖ ^ a⁻¹
  have l : lp w a f = s ^ a := ite_eq_right ha.ne'
  have hs : 0 ≤ s := sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)
  have nz : s ≠ 0 := fun e => (lp_pos hw a hf).ne' (by rw [l,e,Real.zero_rpow ha.ne'])
  refine ⟨fun i => ‖f i‖ ^ a⁻¹ / s,fun _ => div_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) hs,?_,?_⟩
  · simp only [← mul_div_assoc,← sum_div]
    exact div_self nz
  · intro i
    rw [l,Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) hs,
      Real.rpow_inv_rpow (norm_nonneg _) ha.ne',mul_div_cancel₀ _
        (Real.rpow_pos_of_pos (lt_of_le_of_ne hs (Ne.symm nz)) a).ne']

theorem density {a : ℝ} (ha : 0 ≤ a) (f : I → E) :
    ∃ d : I → ℝ, Density w d ∧ ∀ i, ‖f i‖ ≤ lp w a f * (d i) ^ a := by
  rcases ha.eq_or_lt with h | h
  · subst a
    exact ⟨0,by simp [Density],fun i => by simpa [lp_zero] using norm_le_pi_norm f i⟩
  by_cases hf : f = 0
  · subst f
    exact ⟨0,by simp [Density],fun i => by simp [Real.zero_rpow h.ne']⟩
  obtain ⟨d,p,t,e⟩ := density_eq hw h hf
  exact ⟨d,⟨p,t.le⟩,fun i => (e i).le⟩

theorem norm_le_of_density {a R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hR : 0 ≤ R)
    {f : I → E} (h : ∀ d, Density w d → ∑ i, w i * ‖f i‖ * d i ^ (1-a) ≤ R) :
    lp w a f ≤ R := by
  rcases ha.eq_or_lt with z | p
  · subst a
    rw [lp_zero,pi_norm_le_iff_of_nonneg hR]
    intro i
    let d := fun j => if j = i then (w i)⁻¹ else 0
    have hd : Density w d := by
      refine ⟨fun j => by unfold d; split; exact inv_nonneg.mpr (hw i).le; exact le_rfl,?_⟩
      simp [d,mul_ite,(hw i).ne']
    simpa [d,mul_ite,mul_right_comm,(hw i).ne'] using h d hd
  by_cases hf : f = 0
  · subst f
    simpa [lp,p.ne',Real.zero_rpow (inv_pos.mpr p).ne',Real.zero_rpow p.ne'] using hR
  obtain ⟨d,q,t,e⟩ := density_eq hw p hf
  refine le_trans (le_of_eq ?_) (h d ⟨q,t.le⟩)
  calc
    _ = lp w a f * ∑ i, w i * d i := by rw [t,mul_one]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [e i]
      have m := Real.rpow_add_of_nonneg (q i) ha (sub_nonneg.mpr ha')
      rw [add_sub_cancel,Real.rpow_one] at m
      calc
        _ = lp w a f * w i * (d i ^ a * d i ^ (1 - a)) := by rw [← m,mul_assoc]
        _ = _ := by ring

theorem density_bound {d e : I → ℝ} (hd : Density w d) (he : Density w e)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∑ i, w i * d i ^ a * e i ^ (1 - a) ≤ 1 := by
  let b := 1-a
  have hb : 0 ≤ b := sub_nonneg.mpr ha'
  have m : a + b = 1 := add_sub_cancel _ _
  calc
    _ ≤ ∑ i, w i * (a * d i + b * e i) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.geom_mean_le_arith_mean2_weighted ha hb (hd.1 i) (he.1 i) m) (hw i).le
    _ = a * ∑ i, w i * d i + b * ∑ i, w i * e i := by
      simp only [mul_add,sum_add_distrib,mul_sum,mul_left_comm a,mul_left_comm b]
    _ ≤ 1 := by simpa only [mul_one,m] using
      add_le_add (mul_le_mul_of_nonneg_left hd.2 ha) (mul_le_mul_of_nonneg_left he.2 hb)

theorem holder {F : Type*} [NormedAddCommGroup F] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (f : I → E) (g : I → F) :
    ∑ i, w i * ‖f i‖ * ‖g i‖ ≤ lp w a f * lp w (1 - a) g := by
  obtain ⟨d,hd,u⟩ := density hw ha f
  obtain ⟨e,he,v⟩ := density hw (sub_nonneg.mpr ha') g
  have p := lp_nonneg hw a f
  have q := lp_nonneg hw (1-a) g
  calc
    _ ≤ (lp w a f * lp w (1-a) g) * ∑ i, w i * d i ^ a * e i ^ (1-a) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      apply (mul_le_mul (mul_le_mul_of_nonneg_left (u i) (hw i).le) (v i)
        (norm_nonneg _) (mul_nonneg (hw i).le
          (mul_nonneg p (Real.rpow_nonneg (hd.1 _) _)))).trans_eq
      ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg p q) (density_bound hw hd he ha ha')

end CatLib.WeightedLp
