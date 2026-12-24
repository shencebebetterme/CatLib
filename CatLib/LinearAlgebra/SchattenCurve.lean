/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:55:04 +08:00
-/
module

public import CatLib.LinearAlgebra.StripCurve
public import CatLib.LinearAlgebra.SchattenBasic

/-! # Interpolation curves for finite tracial norms

On each singular subspace the phase is fixed on the real segment.
The modulus grows as the corresponding probability density to the
interpolated reciprocal exponent. Constant curves suffice when
both endpoint norms are operator norms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace WeightedLp
variable {a b θ : ℝ}

def interp (θ a b : ℝ) := (1-θ)*a + θ*b

theorem interp_mem (h : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    interp θ a b ∈ Set.Icc (0 : ℝ) 1 := by
  have p := sub_nonneg.mpr h.2
  exact ⟨add_nonneg (mul_nonneg p ha.1) (mul_nonneg h.1 hb.1),
    (add_le_add (mul_le_of_le_one_right p ha.2) (mul_le_of_le_one_right h.1 hb.2)).trans_eq
      (sub_add_cancel _ _)⟩

theorem interp_compl (θ a b : ℝ) : interp θ (1-a) (1-b) = 1 - interp θ a b := by
  unfold interp
  ring

theorem compl_mem (ha : a ∈ Set.Icc (0 : ℝ) 1) : 1-a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩

theorem exp_norm (θ r : ℝ) (z : ℂ) :
    ‖Complex.exp ((z-θ) * r)‖ = Real.exp ((z.re-θ)*r) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem coefficient_bound {c : ℂ} {R d : ℝ} (p : 0 ≤ R)
    (hd : 0 ≤ d) (hc : ‖c‖ ≤ R * d ^ interp θ a b)
    (ha : 0 < interp θ a b) (z : ℂ) :
    ‖Complex.exp ((z-θ) * ((b-a)*Real.log d : ℝ)) * c‖ ≤ R * d ^ interp z.re a b := by
  rw [norm_mul,exp_norm]
  rcases hd.eq_or_lt with e|e
  · subst d
    rw [Real.zero_rpow ha.ne',mul_zero] at hc
    rw [le_antisymm hc (norm_nonneg _),mul_zero]
    exact mul_nonneg p (Real.rpow_nonneg le_rfl _)
  refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,Real.rpow_def_of_pos e,← Real.exp_add,Real.rpow_def_of_pos e]
  unfold interp
  congr 2
  ring

variable {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 < w i)
include hw

theorem curve (h : θ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (f : I → ℂ) :
    ∃ v : ℂ → I → ℂ, (∀ i, StripRegular (fun z => v z i)) ∧ v θ = f ∧
      (∀ z : ℂ, z.re = 0 → lp w a (v z) ≤ lp w (interp θ a b) f) ∧
      (∀ z : ℂ, z.re = 1 → lp w b (v z) ≤ lp w (interp θ a b) f) := by
  have t : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨h.1.le,h.2.le⟩
  rcases (interp_mem t ha hb).1.eq_or_lt with e|e
  · obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr t.2) ha.1)
      (mul_nonneg t.1 hb.1)).mp e.symm
    have za := (mul_eq_zero.mp l).resolve_left (sub_pos.mpr h.2).ne'
    have zb := (mul_eq_zero.mp r).resolve_left h.1.ne'
    refine ⟨fun _ => f,fun _ => .const _,rfl,?_,?_⟩ <;> simp [za,zb,interp]
  obtain ⟨d,hd,hf⟩ := density hw e.le f
  let v (z : ℂ) (i : I) := Complex.exp ((z-θ) * ((b-a)*Real.log (d i) : ℝ)) * f i
  have m (z : ℂ) (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
      lp w (interp z.re a b) (v z) ≤ lp w (interp θ a b) f :=
    lp_le_of_density hw (interp_mem hz ha hb) (lp_nonneg hw _ _) hd
      (fun i => coefficient_bound (lp_nonneg hw _ _) (hd.1 i) (hf i) e z)
  refine ⟨v,fun i => (StripRegular.exp t _).mul (.const _),?_,?_,?_⟩
  · ext1 i
    simp [v]
  · intro z hz
    simpa only [interp,hz,sub_zero,one_mul,zero_mul,add_zero] using
      m z (by rw [hz]; simp)
  intro z hz
  simpa only [interp,hz,sub_self,one_mul,zero_mul,zero_add] using
    m z (by rw [hz]; simp)

end WeightedLp

open WeightedLp

theorem IsPositiveTrace.curve {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) {a b θ : ℝ}
    (h : θ ∈ Set.Ioo (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    ∃ v : ℂ → A, StripCurve v ∧ v θ = x ∧
      (∀ z : ℂ, z.re = 0 → ht.schatten a (v z) ≤ ht.schatten (interp θ a b) x) ∧
      (∀ z : ℂ, z.re = 1 → ht.schatten b (v z) ≤ ht.schatten (interp θ a b) x) := by
  let D := ht.expansion x
  obtain ⟨v,hv,e,l,r⟩ := WeightedLp.curve (D.frame.mass_pos ht) h ha hb D.coeff
  refine ⟨fun z => D.frame.combine (v z),?_,(congrArg D.frame.combine e).trans D.combine,?_,?_⟩
  · simp only [PartialFrame.combine_eq]
    exact StripCurve.sum univ (v := fun i z => v z i • D.frame.vec i)
      (fun i => .smul (hv i) (.const _))
  · intro z hz
    rw [ht.schatten_combine ha]
    exact l z hz
  intro z hz
  rw [ht.schatten_combine hb]
  exact r z hz

end CatLib
