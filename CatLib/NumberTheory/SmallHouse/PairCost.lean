/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:26:45 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.RealPairs
public import CatLib.NumberTheory.SmallHouse.LargeSupport

/-! # The mean square budget for two pairs and a constant -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {N : ℕ} {a b c : ℂ}
namespace Sample
variable (A : Sample N)

theorem mass_conj (ha : a ∈ R N) : A.mass (conj a) = A.mass a :=
  A.mass_perm (Complex.conjAe.restrictScalars ℚ) ha

theorem mass_zero : A.mass 0 = 0 := by simp [mass]

theorem mass_value {r : ℝ} (h : ∀ σ : Aut, ‖σ a‖^2 = r) : A.mass a = r := by
  unfold mass
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr A.nonempty.ne')

theorem mass_torsion (ha : IsOfFinOrder a) : A.mass a = 1 :=
  A.mass_value (by intro σ; rw [torsion_norm ha,one_pow])

def cost (a b c : ℂ) : ℝ := 6 * (2*A.mass a + 2*A.mass b + A.mass c) +
  A.mass (a-conj a) + A.mass (b-conj b) +
  2*(A.mass (a-b) + A.mass (a-conj b) + A.mass (a-c) + A.mass (b-c))

theorem cost_comm (ha : a ∈ R N) (hb : b ∈ R N) : A.cost b a c = A.cost a b c := by
  have e := A.mass_conj (sub_mem hb (conj_mem ha))
  rw [map_sub,starRingEnd_self_apply,A.mass_sub_comm (conj b)] at e
  unfold cost
  rw [A.mass_sub_comm b a,← e]
  ring

theorem cost_unit (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N)
    (za : a ≠ 0) (zb : b ≠ 0) (h : A.cost a b c < 115/3) : IsOfFinOrder a := by
  apply A.torsion_of_mass_lt A.pos dvd_rfl ma za
  by_contra! big
  unfold cost at h
  have la := A.mass_nonneg (a-conj a)
  have lb := A.mass_nonneg (b-conj b)
  have ab := A.mass_nonneg (a-b)
  have ac := A.mass_nonneg (a-conj b)
  have x := A.mass_nonneg (a-c)
  have y := A.mass_nonneg (b-c)
  have t := A.one_le_mass mb zb
  have z (hz : c = 0) : 7 * (2*A.mass a + 2*A.mass b) +
      2*(A.mass (a-b) + A.mass (a-conj b)) < 115/3 := by
    rw [hz,A.mass_zero,sub_zero,sub_zero] at h
    linarith
  have low : A.mass b < 3/2 := by
    by_cases zero : c = 0
    · linarith [z zero]
    linarith [A.one_le_mass mc zero]
  have diff : a ≠ b := fun e => low.not_ge (e ▸ big)
  have diff' : a ≠ conj b := by
    intro e
    rw [e,A.mass_conj mb] at big
    linarith
  have u := A.one_le_mass (sub_mem ma mb) (sub_ne_zero.mpr diff)
  have v := A.one_le_mass (sub_mem ma (conj_mem mb)) (sub_ne_zero.mpr diff')
  by_cases zero : c = 0
  · linarith [z zero]
  linarith [A.one_le_mass mc zero]

theorem mass_triangle (ma : a ∈ R N) (mc : c ∈ R N) (real : conj c = c)
    (ua : IsOfFinOrder a) (uc : IsOfFinOrder c) (ud : IsOfFinOrder (a-c)) :
    A.mass (a-conj a) = 3 := by
  apply A.mass_value
  intro σ
  have cr : (σ c).im = 0 := by
    have e := congrArg Complex.im ((conj_comm A.pos mc σ).trans (congrArg σ real))
    rw [Complex.conj_im] at e
    linarith
  have x := Harmonic.sq_coords (torsion_norm ua σ)
  have y := Harmonic.sq_coords (torsion_norm uc σ)
  have z := Harmonic.sq_coords (torsion_norm ud σ)
  rw [map_sub,Complex.sub_re,Complex.sub_im,cr,sub_zero] at z
  rw [cr] at y
  have e : 2*(σ a).re*(σ c).re = 1 := by linarith
  have l : (2*(σ a).re)^2 = 1 := by
    rw [← mul_one ((2*(σ a).re)^2),← (show (σ c).re^2 = 1 by linarith),← mul_pow,e,one_pow]
    linarith
  rw [map_sub,← conj_comm A.pos ma,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  linarith

end Sample


namespace Sample
variable (A : Sample N)

private theorem off_axis (ma : a ∈ R N) (mc : c ∈ R N) (rc : conj c = c)
    (ua : IsOfFinOrder a) (uc : IsOfFinOrder c) (ne : a ≠ conj a) :
    4 ≤ A.mass (a-conj a) + 2*A.mass (a-c) := by
  have nz : a-c ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact ne rc.symm)
  have v := sub_mem ma mc
  rcases lt_or_ge (A.mass (a-c)) (3/2) with h|h
  · linarith [A.mass_triangle ma mc rc ua uc (A.torsion_of_mass_lt A.pos dvd_rfl v nz h),
      A.one_le_mass v nz]
  linarith [A.one_le_mass (sub_mem ma (conj_mem ma)) (sub_ne_zero.mpr ne)]

theorem cost_real (ma : a ∈ R N) (mb : b ∈ R N) (mc : c ∈ R N) (rc : conj c = c)
    (ua : IsOfFinOrder a) (ub : IsOfFinOrder b) (zc : c ≠ 0)
    (h : A.cost a b c < 115/3) : conj a = a := by
  by_contra ne
  have na := A.one_le_mass (sub_mem ma (conj_mem ma)) (sub_ne_zero.mpr (Ne.symm ne))
  have nc := A.one_le_mass (sub_mem ma mc) (sub_ne_zero.mpr
    (show a ≠ c by rintro rfl; exact ne rc))
  have low := A.one_le_mass mc zc
  unfold cost at h
  rw [A.mass_torsion ua,A.mass_torsion ub] at h
  have u := A.mass_nonneg (b-conj b)
  have v := A.mass_nonneg (b-c)
  by_cases rb : conj b = b
  · have l := A.one_le_mass (sub_mem ma mb) (sub_ne_zero.mpr
      (show a ≠ b by rintro rfl; exact ne rb))
    rw [rb] at h
    have uc := A.torsion_of_mass_lt A.pos dvd_rfl mc zc (by linarith [A.mass_nonneg (b-b)])
    have s := A.off_axis ma mc rc ua uc (Ne.symm ne)
    by_cases bc : b = c
    · rw [bc] at l h
      rcases lt_or_ge (A.mass (a-c)) (3/2) with e|e
      · have ud := A.torsion_of_mass_lt A.pos dvd_rfl (sub_mem ma mc)
          (sub_ne_zero.mpr (show a ≠ c by rintro rfl; exact ne rc)) e
        linarith [A.mass_triangle ma mc rc ua uc ud,A.mass_nonneg (c-c)]
      linarith [A.mass_nonneg (c-c)]
    linarith [A.one_le_mass (sub_mem mb mc) (sub_ne_zero.mpr bc),A.mass_nonneg (b-b)]
  have nb := A.one_le_mass (sub_mem mb (conj_mem mb)) (sub_ne_zero.mpr (Ne.symm rb))
  have nb' := A.one_le_mass (sub_mem mb mc) (sub_ne_zero.mpr
    (show b ≠ c by rintro rfl; exact rb rc))
  have cross : 1 ≤ A.mass (a-b) + A.mass (a-conj b) := by
    by_cases ab : a = b
    · rw [ab]
      linarith [A.mass_nonneg (b-b)]
    linarith [A.one_le_mass (sub_mem ma mb) (sub_ne_zero.mpr ab),A.mass_nonneg (a-conj b)]
  have uc := A.torsion_of_mass_lt A.pos dvd_rfl mc zc (by linarith)
  linarith [A.off_axis ma mc rc ua uc (Ne.symm ne),A.off_axis mb mc rc ub uc (Ne.symm rb)]

end Sample

end CatLib.CyclotomicMean
