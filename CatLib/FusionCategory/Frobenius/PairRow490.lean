/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:29:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairIndexSquare

/-! # Restriction row arithmetic at adjoint dimension 490 -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron
open Finset
open scoped Classical
set_option maxHeartbeats 3000000

private theorem row490 {r l : ℤ} (hr : 0 ≤ r) (hl : 0 ≤ l)
    (small : (r-3*l)^2 ≤ 100) (vs : (r-2*l)^2 ≤ 98)
    (dv : r ≠ 0 → 3*r+l ∣ 140 ∧ 3*r+l ∣ 7*(r-3*l)) :
    (r = 11 ∧ l = 2) ∨
      (0 ≤ (r-3*l)*(r-2*l) ∧ 3 ∣ (r-3*l)*(r-2*l)) := by
  by_cases zero : r = 0
  · subst r
    right
    constructor
    · nlinarith
    exact ⟨2*l^2,by ring⟩
  obtain ⟨h,k⟩ := dv zero
  have low : -10 ≤ r-3*l := by nlinarith
  have high : r-3*l ≤ 10 := by nlinarith
  have choices : 3*r+l = 4 ∨ 3*r+l = 5 ∨ 3*r+l = 7 ∨ 3*r+l = 10 ∨
      3*r+l = 14 ∨ 3*r+l = 20 ∨ 3*r+l = 28 ∨ 3*r+l = 35 ∨
      3*r+l = 70 ∨ 3*r+l = 140 := by
    have h' : (3*r+l).toNat ∣ 140 := by
      have eq : ((3*r+l).toNat : ℤ) = 3*r+l := by omega
      rw [← eq] at h
      exact_mod_cast h
    have mem := Nat.mem_divisors.mpr ⟨h',by decide⟩
    rw [show Nat.divisors 140 = {1,2,4,5,7,10,14,20,28,35,70,140} by decide] at mem
    simp only [mem_insert,mem_singleton] at mem
    omega
  have vh : r-2*l ≤ 9 := by nlinarith
  have list : (r = 11 ∧ l = 2) ∨ r = 3*l ∨ r = 2*l ∨ l = 2*r := by
    rcases choices with h|h|h|h|h|h|h|h|h|h <;> rw [h] at k <;> omega
  rcases list with h|h|h|h
  · exact Or.inl h
  · simp [h]
  · simp [h]
  subst l
  exact .inr ⟨by nlinarith,5*r^2,by ring⟩

private theorem twice_le {ι : Type*} [Fintype ι] (F : ι → ℤ)
    (nn : ∀ i, 0 ≤ F i) (i j : ι) (ne : i ≠ j) (same : F i = F j) :
    2 * F i ≤ ∑ t, F t := by
  rw [← add_sum_erase _ _ (mem_univ i),two_mul]
  apply add_le_add_right
  rw [same]
  exact single_le_sum (fun t _ => nn t) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)

/-- In the row table with these moments the column r - 2l is
supported entirely on (11,2), with exactly four such rows. -/
theorem force490 {ι : Type*} [Fintype ι] (r l : ι → ℕ)
    (paired : ∀ i, r i ≠ 0 → ∃ j, i ≠ j ∧ r j = r i ∧ l j = l i)
    (dv : ∀ i, r i ≠ 0 → (3*r i+l i : ℤ) ∣ 140 ∧ (3*r i+l i : ℤ) ∣ 7*(r i-3*l i : ℤ))
    (ww : ∑ i, ((r i : ℤ)-3*l i)^2 = 200)
    (vv : ∑ i, ((r i : ℤ)-2*l i)^2 = 196)
    (wv : ∑ i, ((r i : ℤ)-3*l i)*(r i-2*l i : ℤ) = 140) :
    ∀ i, (49 : ℤ) ∣ (r i-2*l i : ℤ)*(3*r i+l i : ℤ) := by
  let w (i : ι) : ℤ := r i-3*l i
  let v (i : ι) : ℤ := r i-2*l i
  let E (i : ι) : ℤ := if r i = 11 ∧ l i = 2 then 1 else 0
  have en (i : ι) : 0 ≤ E i := by unfold E; split <;> decide
  have bounds (i : ι) : 49*E i ≤ v i^2 ∧ 0 ≤ w i*v i - 35*E i ∧ 3 ∣ w i*v i - 35*E i := by
    by_cases h : r i = 0
    · rw [show E i = 0 by simp [E,h],mul_zero,mul_zero,sub_zero]
      refine ⟨sq_nonneg _,?_,2*(l i : ℤ)^2,?_⟩
      · unfold w v
        rw [h, Nat.cast_zero]
        nlinarith
      unfold w v
      rw [h, Nat.cast_zero]
      ring
    obtain ⟨j,ne,a,b⟩ := paired i h
    have s := twice_le (fun k => w k^2) (fun _ => sq_nonneg _) i j ne (by simp [w,a,b])
    have t := twice_le (fun k => v k^2) (fun _ => sq_nonneg _) i j ne (by simp [v,a,b])
    change ∑ i, w i^2 = 200 at ww
    change ∑ i, v i^2 = 196 at vv
    rw [ww] at s
    rw [vv] at t
    by_cases flag : r i = 11 ∧ l i = 2
    · norm_num [v,w,E,flag.1,flag.2]
    have row := row490 (Int.natCast_nonneg (r i)) (Int.natCast_nonneg (l i))
      (show w i^2 ≤ 100 by omega) (show v i^2 ≤ 98 by omega) (fun _ => dv i h)
    have rest := row.resolve_left (by exact_mod_cast flag)
    simp only [E,ite_eq_right flag,mul_zero,sub_zero]
    exact ⟨sq_nonneg _,rest⟩
  have d : (3 : ℤ) ∣ ∑ i, (w i*v i - 35*E i) := dvd_sum fun i _ => (bounds i).2.2
  have nonneg := sum_nonneg (s := univ) (fun i _ => (bounds i).2.1)
  change ∑ i, w i*v i = 140 at wv
  rw [sum_sub_distrib,wv,← mul_sum] at d nonneg
  have ex : ∃ i, r i = 11 ∧ l i = 2 := by
    by_contra no
    have z : ∑ i, E i = 0 := sum_eq_zero fun i _ => ite_eq_right fun h => no ⟨i,h⟩
    omega
  obtain ⟨i,a,b⟩ := ex
  obtain ⟨j,ne,c,e⟩ := paired i (by omega)
  have low := twice_le E en i j ne (by simp [E,c,e])
  rw [show E i = 1 by simp [E,a,b]] at low
  have four : ∑ i, E i = 4 := by omega
  have eq : ∑ i, 49*E i = ∑ i, v i^2 := by
    change ∑ i, v i^2 = 196 at vv
    rw [← mul_sum,four,vv]; norm_num
  intro k
  have sat := (sum_eq_sum_iff_of_le (fun i _ => (bounds i).1)).mp eq k (mem_univ _)
  by_cases h : r k = 11 ∧ l k = 2
  · norm_num [h.1,h.2]
  have z : (r k : ℤ)-2*l k = 0 := by
    rw [show E k = 0 from ite_eq_right h,mul_zero] at sat
    exact sq_eq_zero_iff.mp sat.symm
  rw [z,zero_mul]
  exact dvd_zero _

end CatLib.Frobenius.Tower.Perron
