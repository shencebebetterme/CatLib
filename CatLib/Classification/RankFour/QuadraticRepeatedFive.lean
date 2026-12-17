/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:47:40 +08:00
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The repeated-codegree-five endpoint in the quadratic rank-four bound -/

@[expose] public section
namespace CatLib.RankFour
open IntermediateField

private theorem sqrt_five_independent (a b : ℚ) (h : (a:ℝ)+b*Real.sqrt 5 = 0) : a = 0 ∧ b = 0 := by
  have irr : Irrational (Real.sqrt 5) := by
    simpa using (irrational_sqrt_natCast_iff.mpr (by norm_num : ¬ IsSquare 5))
  have b0 : b = 0 := by
    by_contra hb
    apply irr
    refine ⟨-a/b, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb)).mpr
    linarith only [h]
  exact ⟨by exact_mod_cast (show (a:ℝ) = 0 by simpa [b0] using h), b0⟩

private theorem sqrt_five_coordinates {x : ℝ} (h : x ∈ ℚ⟮Real.sqrt 5⟯) :
    ∃ a b : ℚ, x = a + b*Real.sqrt 5 := by
  have five := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  induction h using adjoin_induction with
  | mem x hx => obtain rfl : x = Real.sqrt 5 := hx; exact ⟨0,1,by simp⟩
  | algebraMap x => exact ⟨x,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | inv x _ hx =>
    obtain ⟨a,b,rfl⟩ := hx
    by_cases z : (a:ℝ)+b*Real.sqrt 5 = 0
    · exact ⟨0,0,by simp [z]⟩
    have conj : (a:ℝ)-b*Real.sqrt 5 ≠ 0 := by
      intro hc
      obtain ⟨az,bz⟩ := sqrt_five_independent a (-b) (by push_cast; linarith only [hc])
      simp_all
    have prod : ((a:ℝ)+b*Real.sqrt 5)*(a-b*Real.sqrt 5) = (a:ℝ)^2-5*(b:ℝ)^2 := by
      nlinarith only [congrArg ((b:ℝ)^2*·) five]
    refine ⟨a/(a^2-5*b^2),-b/(a^2-5*b^2),?_⟩
    push_cast
    calc
      _ = ((a:ℝ)-b*Real.sqrt 5)/(a^2-5*(b:ℝ)^2) := by rw [← prod]; field_simp [z,conj]
      _ = _ := by ring
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c+5*b*d,a*d+b*c,?_⟩
    push_cast
    nlinarith only [congrArg ((b:ℝ)*(d:ℝ)*·) five]

/-- An integer with a real square root in ℚ(√5) has square class either one or five. -/
theorem square_class_of_sqrt_mem_five {Δ : ℤ} (hp : 0 ≤ Δ) (h : Real.sqrt (Δ:ℝ) ∈ ℚ⟮Real.sqrt 5⟯) :
    IsSquare (Δ : ℚ) ∨ IsSquare ((Δ : ℚ)/5) := by
  obtain ⟨a,b,here⟩ := sqrt_five_coordinates h
  have sq := Real.sq_sqrt (by exact_mod_cast hp : 0 ≤ (Δ:ℝ))
  rw [here] at sq
  have five := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have eq := sqrt_five_independent (a^2+5*b^2-Δ) (2*a*b) (by
    push_cast
    nlinarith only [sq, congrArg ((b:ℝ)^2*·) five])
  rcases mul_eq_zero.mp eq.2 with zero | zero
  · right
    have a0 : a = 0 := (mul_eq_zero.mp zero).resolve_left (by norm_num)
    refine ⟨b, ?_⟩
    rw [a0] at eq
    linarith only [eq.1]
  · left
    refine ⟨a, ?_⟩
    rw [zero] at eq
    linarith only [eq.1]

/-- Last case of Theorem 7.12. The D-number divisibility and the quadratic
field alone exclude the remaining interval 1000 ≤ D < 3000. -/
theorem repeated_five_dimension_lt_1000 (m Δ : ℤ) (D D' : ℝ)
    (discr : Δ = 9*m^2-8*m+4) (positive : 0 < Δ) (below : D < 3000)
    (dn : 5*Δ ∣ (3*Δ)^2) (field : Real.sqrt (Δ:ℝ) ∈ ℚ⟮Real.sqrt 5⟯)
    (trace : D+D' = 3*Δ) (conj : 0 < D') (reciprocal : 1/D' = 3/5-1/D) : D < 1000 := by
  by_contra! big
  have low : 1/2 < 1/D' := by
    have bound := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) < 1000) big
    linarith only [reciprocal, bound]
  have aux := (lt_div_iff₀ conj).mp low
  have small : Δ < 1001 := by
    exact_mod_cast (show (Δ:ℝ) < 1001 by linarith only [aux, trace, below])
  obtain ⟨k,hk⟩ := dn
  have eq : 9*Δ = 5*k := by
    apply mul_left_cancel₀ positive.ne' (show Δ*(9*Δ) = Δ*(5*k) by linarith only [hk])
  have div : 5 ∣ Δ := ⟨2*Δ-k, by linarith only [eq]⟩
  have lo : -10 ≤ m := by nlinarith only [discr, small, sq_nonneg (m+11)]
  have hi : m ≤ 11 := by nlinarith only [discr, small, sq_nonneg (m-11)]
  have range : Δ = 805 ∨ Δ = 180 ∨ Δ = 5 ∨ Δ = 280 := by
    subst Δ
    interval_cases m <;> norm_num at div <;> norm_num at small <;> norm_num
  have sq := square_class_of_sqrt_mem_five positive.le field
  rcases range with rfl | rfl | rfl | rfl <;> norm_num at sq <;> norm_num at trace <;>
    linarith only [trace, conj, big]

end CatLib.RankFour
