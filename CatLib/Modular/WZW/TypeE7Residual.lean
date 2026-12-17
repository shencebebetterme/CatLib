/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:41:13 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Collision
public import CatLib.Modular.WZW.TypeE7Determinant

/-! # Isolating the four critical E₇ shifts

At a weight with coordinates (r,0,0,0,0,0,1), the four allowed
residual indices are 0, 1, 11 and 12. The four scaled tests yield
the nonvanishing determinant calculated in `TypeE7Determinant`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType Critical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {k : ℕ}
local notation "W" => Weight DynkinType.E₇ (k+1)
local notation "T" => v k

namespace Critical

private theorem shift (r : ℕ) (j : Fin 28) :
    position ![r,0,0,0,0,0,1] j =
      position ![0,0,0,0,0,0,1] j + simpleCoeff j 0 * (r : ℤ) := by
  simp [position,twicePair]
  ring

private theorem times (q : ℂ) (hq : q ≠ 0) (A n : ℕ) (z : ℤ)
    (h : (A : ℤ) + z = n) : q ^ A * q ^ z = q ^ n := by
  rw [← zpow_natCast,← zpow_add₀ hq,h,zpow_natCast]

theorem value_eq (a : Weight .E₇ k) (r : ℕ) (ha : a.val = ![r,0,0,0,0,0,1])
    (x : W) (i : Fin 4) (h : x.degree = a.degree + eps (row i)) :
    (T)^33 * ((T)^r)^2 * (∑ j, y k x.val j) = value (T) ((T)^r) i := by
  have hc : ∀ j : Fin 28, simpleCoeff j 0 = if j.val < 12 then 2 else 0 := by decide +kernel
  rw [value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨e,b⟩ := exponent_eq i j
  have hp := position_shift a x _ h j
  rw [ha,shift,hc] at hp
  rw [y,letter_eq,mul_add,← zpow_neg,← pow_mul,← pow_add]
  split_ifs at hp ⊢
  · rw [← pow_mul,← pow_add]
    congr 1 <;> apply times _ (v_ne_zero _) <;> omega
  · rw [mul_add,← pow_add,← pow_add]
    congr 1 <;> apply times _ (v_ne_zero _) <;> omega

theorem ratio_eq (a : Weight .E₇ k) (r : ℕ) (ha : a.val = ![r,0,0,0,0,0,1])
    (i : Fin 4) : letter k a.val 0 / letter k a.val (row i) =
    ratio (T) ((T)^r) i := by
  rw [letter_eq,letter_eq,← zpow_sub₀ (v_ne_zero k),ha]
  have e : position ![r,0,0,0,0,0,1] 0 - position ![r,0,0,0,0,0,1] (row i) =
      (![0,4,24,14+r*2] i : ℕ) := by
    fin_cases i <;> norm_num [row,position,twicePair,simpleCoeff] <;> omega
  rw [e,zpow_natCast]
  fin_cases i <;> simp [ratio,pow_add,pow_mul]

theorem inverse_eq (q w : ℂ) (hq : q ≠ 0) (hw : w ≠ 0) (i : Fin 4) :
    q^24*w^2 * (ratio q w i)⁻¹ = inverse q w i := by
  fin_cases i <;> simp [ratio,inverse] <;> field_simp

end Critical

theorem residual_zero (a : Weight .E₇ k) (hk : 3 ≤ k) (hk' : k ≤ 30)
    (r : ℕ) (_hr : 1 ≤ r) (ha : a.val = ![r,0,0,0,0,0,1])
    (f R : W → ℂ)
    (hs : ∀ (x : W) (i : Fin 28), x.degree = a.degree + eps i →
      R x = letter k a.val 0 / letter k a.val i)
    (supp : ∀ x, f x ≠ 0 → ∃ i, (i=0 ∨ i=1 ∨ i=11 ∨ i=12) ∧ x.degree = a.degree + eps i)
    (ho : (1 : W → ℂ) ∈ tests f) (hR : R ∈ tests f)
    (hi : (fun x => (R x)⁻¹) ∈ tests f)
    (hp : (fun x : W => ∑ j, y k x.val j) ∈ tests f) (x : W) : f x = 0 := by
  have hrk : 2*r+1 ≤ k := by
    have h := a.property
    rw [ha,level_eq] at h
    simpa using h
  let w := (T)^r
  refine four_tests a f R hs ho hR hi hp row ?_ ?_ _ _ _ ((T)^24*w^2) ((T)^33*w^2)
    (ratio_eq a r ha) (inverse_eq _ _ (v_ne_zero _) (pow_ne_zero _ (v_ne_zero _)))
    (value_eq a r ha) (det_twelve hk hk' r hrk) x
  · intro i j
    revert i j
    decide +kernel
  intro z hz
  obtain ⟨i,hj,h⟩ := supp z hz
  rcases hj with rfl|rfl|rfl|rfl
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

end CatLib.WZW.TypeE7
