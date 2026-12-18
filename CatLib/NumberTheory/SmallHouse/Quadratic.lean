/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:33:11 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Maximum

/-! # Quadratic squares of real cyclotomic integers -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem two_images {x : ℂ} (h : IsIntegral ℤ x) (deg : (minpoly ℤ x).natDegree ≤ 2) :
    ∃ τ : Aut, τ (τ x) = x ∧ ∀ σ : Aut, σ x = x ∨ σ x = τ x := by
  by_cases fixed : ∀ τ : Aut, τ x = x
  · exact ⟨AlgEquiv.refl,rfl,fun σ => .inl (fixed σ)⟩
  push Not at fixed
  obtain ⟨τ,ne⟩ := fixed
  have eq : ({x,τ x} : Finset ℂ) = orbit x := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ((mem_orbit h).mpr ⟨AlgEquiv.refl,rfl⟩)
        (singleton_subset_iff.mpr ((mem_orbit h).mpr ⟨τ,rfl⟩))
    · rw [orbit_degree h,card_pair_eq_two_iff.mpr (Ne.symm ne)]
      exact deg
  have all (σ : Aut) : σ x = x ∨ σ x = τ x := by
    have mem := (mem_orbit h).mpr ⟨σ,rfl⟩
    simpa [← eq] using mem
  exact ⟨τ,(all (τ.trans τ)).resolve_right (fun e => ne (τ.injective e)),all⟩

/-- For a square in a quadratic field the norm must be a square or become a
square after multiplication by the discriminant. The two cases distinguish
whether the automorphism exchanging the roots has square +1 or -1 on z. -/
theorem quadratic_data {z : ℂ} (h : IsCyclotomicInteger z)
    (deg : (minpoly ℤ (z^2)).natDegree ≤ 2) :
    ∃ (τ : Aut) (a b : ℤ), (a : ℂ) = z^2 + (τ z)^2 ∧ (b : ℂ) = z^2 * (τ z)^2 ∧
      (IsSquare b ∨ IsSquare (b * (a^2 - 4*b))) := by
  obtain ⟨n,pos,hz⟩ := conductor h
  have iz := integral pos hz
  obtain ⟨τ,e,all⟩ := two_images (iz.pow 2) deg
  simp only [map_pow] at e all
  have it := integral pos (aut_mem hz τ)
  have swap (σ : Aut) : (σ z = z ∨ σ z = -z) ∨ (σ z = τ z ∨ σ z = -τ z) :=
    (all σ).imp sq_eq_sq_iff_eq_or_eq_neg.mp sq_eq_sq_iff_eq_or_eq_neg.mp
  have perm (σ : Aut) :
      (σ z ^ 2 = z^2 ∧ σ (τ z)^2 = τ z ^ 2) ∨ (σ z ^ 2 = τ z ^ 2 ∧ σ (τ z)^2 = z^2) := by
    rw [comm pos σ τ hz,← map_pow τ (σ z)]
    rcases all σ with l|r
    · exact .inl ⟨l,by rw [l,map_pow]⟩
    · exact .inr ⟨r,by rw [r,map_pow,e]⟩
  obtain ⟨a,ha⟩ := integer_of_fixed_complex ((iz.pow 2).add (it.pow 2)) fun σ => by
    rw [map_add,map_pow,map_pow]
    rcases perm σ with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    ring
  obtain ⟨b,hb⟩ := integer_of_fixed_complex ((iz.pow 2).mul (it.pow 2)) fun σ => by
    rw [map_mul,map_pow,map_pow]
    rcases perm σ with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    ring
  refine ⟨τ,a,b,ha,hb,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with p|p
  · obtain ⟨k,hk⟩ := integer_of_fixed_complex (iz.mul it) fun σ => by
      rw [map_mul,comm pos σ τ hz]
      rcases swap σ with (l|l)|(l|l) <;> simp [l,p,mul_comm]
    left
    refine ⟨k,?_⟩
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul,hk,hb]
    ring
  · obtain ⟨k,hk⟩ := integer_of_fixed_complex ((iz.mul it).mul ((iz.pow 2).sub (it.pow 2))) fun σ => by
      rw [map_mul,map_mul,map_sub,map_pow,map_pow,comm pos σ τ hz]
      rcases swap σ with (l|l)|(l|l) <;> simp [l,p] <;> ring
    right
    refine ⟨k,?_⟩
    apply Int.cast_injective (α := ℂ)
    push_cast
    rw [ha,hb,hk]
    ring


private theorem possible {a b : ℤ} {x y : ℝ} (lo : 4 < x) (hi : x ≤ (76/33)^2)
    (hy : 0 ≤ y) (le : y ≤ x) (ha : (a : ℝ) = x+y) (hb : (b : ℝ) = x*y)
    (sq : IsSquare b ∨ IsSquare (b * (a^2 - 4*b))) :
    (a = 5 ∧ b = 1) ∨ (a = 6 ∧ b = 4) ∨ (a = 7 ∧ b = 9) ∨ b = 5*a - 25 := by
  have low : 5 ≤ a := by
    have : (4 : ℤ) < a := by exact_mod_cast (by linarith : (4 : ℝ) < a)
    omega
  have high : a ≤ 10 := by
    have : a < (11 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 11)
    omega
  have nonneg : 0 ≤ b := by exact_mod_cast (hb.symm ▸ mul_nonneg (by linarith : 0 ≤ x) hy : (0 : ℝ) ≤ b)
  have lb : 5776*1089*a - 5776^2 ≤ 1089^2*b := by
    have p := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (le.trans hi))
    exact_mod_cast (by nlinarith : 5776*1089*(a : ℝ) - 5776^2 ≤ 1089^2*b)
  have ub : 4*b ≤ a^2 := by
    exact_mod_cast (by rw [ha,hb]; nlinarith [sq_nonneg (x-y)] : 4*(b : ℝ) ≤ (a : ℝ)^2)
  have ub' : a ≤ 8 → b < 4*a - 16 := by
    intro u
    have u' : (a : ℝ) ≤ 8 := by exact_mod_cast u
    have p := mul_neg_of_pos_of_neg (sub_pos.mpr lo) (by linarith : y-4 < 0)
    exact_mod_cast (by linarith : (b : ℝ) < 4*a - 16)
  have pairs : (a = 5 ∧ b = 1) ∨ (a = 6 ∧ b = 4) ∨ (a = 7 ∧ b = 9) ∨ b = 5*a - 25 ∨
      (a = 5 ∧ b = 2) ∨ (a = 5 ∧ b = 3) ∨ (a = 6 ∧ b = 6) ∨
      (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 11) := by
    interval_cases a <;> norm_num at ub <;> omega
  rcases pairs with h|h|h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  all_goals exact False.elim ((by decide +kernel : ¬ _) sq)


private theorem roots {a b : ℤ} {x y : ℝ} (lo : 4 < x) (hi : x ≤ (76/33)^2)
    (hy : 0 ≤ y) (le : y ≤ x) (ha : (a : ℝ) = x+y) (hb : (b : ℝ) = x*y)
    (sq : IsSquare b ∨ IsSquare (b * (a^2 - 4*b))) :
    x = (5 + Real.sqrt 21)/2 ∨ x = 5 ∨ x = 3 + Real.sqrt 5 ∨ x = (7 + Real.sqrt 13)/2 := by
  have e : 2*x - a = Real.sqrt ((a:ℝ)^2 - 4*b) := by
    rw [ha,hb,show (x+y)^2 - 4*(x*y) = (x-y)^2 by ring,Real.sqrt_sq (by linarith)]
    ring
  rcases possible lo hi hy le ha hb sq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · norm_num at e
    exact .inl (by linarith)
  · norm_num at e
    rw [show (20:ℝ) = 4*5 by norm_num,Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at e
    exact .inr (.inr (.inl (by linarith)))
  · norm_num at e
    exact .inr (.inr (.inr (by linarith)))
  · rw [h] at hb
    push_cast at hb
    rw [ha] at hb
    have p : (x-5)*(y-5) = 0 := by linarith
    right
    left
    rcases mul_eq_zero.mp p with h|h
    · linarith
    have top : a ≤ 10 := by
      have : a < (11 : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) < 11)
      omega
    linarith [show (a : ℝ) ≤ 10 by exact_mod_cast top]

/-- Four of the five exceptional values. The seventh-root case has cubic square. -/
def RadicalValue (d : ℝ) : Prop :=
  d = (Real.sqrt 7 + Real.sqrt 3)/2 ∨ d = Real.sqrt 5 ∨
  d = Real.sqrt (3 + Real.sqrt 5) ∨ d = (1 + Real.sqrt 13)/2

/-- The small-dimension list when the square has degree at most two. -/
theorem quadratic {d : ℝ} (h : IsCyclotomicInteger (d : ℂ))
    (maximal : ∀ σ : Aut, ‖σ (d : ℂ)‖ ≤ d) (lo : 2 < d) (hi : d ≤ 76/33)
    (deg : (minpoly ℤ ((d : ℂ)^2)).natDegree ≤ 2) : RadicalValue d := by
  obtain ⟨τ,a,b,ha,hb,sq⟩ := quadratic_data h deg
  obtain ⟨n,pos,hz⟩ := conductor h
  have v : ((‖τ (d : ℂ)‖^2 : ℝ) : ℂ) = (τ (d : ℂ))^2 := by
    simpa [pow_two] using norm_sq_cast pos hz τ
  rw [← v] at ha hb
  have ha' : (a : ℝ) = d^2 + ‖τ (d : ℂ)‖^2 := by exact_mod_cast ha
  have hb' : (b : ℝ) = d^2 * ‖τ (d : ℂ)‖^2 := by exact_mod_cast hb
  rcases roots (by nlinarith) (pow_le_pow_left₀ (by linarith) hi 2) (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (maximal τ) 2) ha' hb' sq with r|r|r|r
  · left
    apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
    rw [r,show (21:ℝ) = 7*3 by norm_num,Real.sqrt_mul (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num),Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · exact .inr (.inl (by rw [← r,Real.sqrt_sq (by linarith)]))
  · exact .inr (.inr (.inl (by rw [← r,Real.sqrt_sq (by linarith)])))
  · right; right; right
    apply (sq_eq_sq₀ (by linarith) (by positivity)).mp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)]

end CatLib.CyclotomicMean
